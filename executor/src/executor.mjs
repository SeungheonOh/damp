// Generic executor for Damp contracts.
//
// One interpreter for every contract: it walks the circuit IR exported by the
// Lean compiler (contract.json), the same statement list the ZKIR was emitted
// from. It calls witnesses, runs ledger operations through the Compact runtime
// and records the proof data the prover checks against the circuit.
//
// What it does is DEFINED by `Exec.run` in Damp/Executor/Spec.lean (with
// `Expr.eval` and `Range.holds` from Damp/IR/Semantics.lean); the section "the
// definition" below mirrors it clause by clause, and test/executor.sh checks
// the two against each other. See docs/executor.md.
//
// Inside a circuit every value is a field element (BigInt). Types only matter
// at the boundary: arguments, results, witness values and ledger cells.
// The typed IR adds values of the other ZKIR types (points, curve scalars and
// base field elements, Bool, Byte, Bytes<N>); see "typed values" below.

import * as rt from '@midnight-ntwrk/compact-runtime';

/** The contract.json format this executor reads (Damp/Compile/Export.lean writes it). */
export const FORMAT = 'damp-contract/5';

export const MODULUS = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
const mod = (x) => ((x % MODULUS) + MODULUS) % MODULUS;

const bitLen = (n) => (n === 0n ? 0 : n.toString(2).length);

// ---------------------------------------------------------------- bytes
//
// `n` bytes occupy ceil(n/31) field elements ("limbs"), most significant limb
// first: with X the bytes read as a little-endian integer,
// limb[j] = (X >> 248·(L−1−j)) mod 2^248.

const LIMB = 248n;
const LIMB_MASK = (1n << LIMB) - 1n;
const byteLimbs = (n) => Math.ceil(n / 31);

function bytesToLimbs(bytes, n) {
  let x = 0n;
  for (let i = Math.min(bytes.length, n) - 1; i >= 0; i--) x = (x << 8n) | BigInt(bytes[i]);
  const count = byteLimbs(n);
  return Array.from({ length: count }, (_, j) => (x >> (LIMB * BigInt(count - 1 - j))) & LIMB_MASK);
}

function limbsToBytes(limbs, n) {
  let x = 0n;
  for (const limb of limbs) x = (x << LIMB) | limb;
  const out = new Uint8Array(n);
  for (let i = 0; i < n; i++) { out[i] = Number(x & 0xffn); x >>= 8n; }
  return out;
}

const stripTrailingZeros = (bytes) => {
  let end = bytes.length;
  while (end > 0 && bytes[end - 1] === 0) end--;
  return bytes.slice(0, end);
};

// ---------------------------------------------------------------- primitive types

const descriptor = (ty) => {
  switch (ty.kind) {
    case 'field': return rt.CompactTypeField;
    case 'bool': return rt.CompactTypeBoolean;
    case 'uint': {
      const max = BigInt(ty.max);
      return new rt.CompactTypeUnsignedInteger(max, Math.ceil(bitLen(max) / 8));
    }
    case 'bytes': return new rt.CompactTypeBytes(ty.length);
    case 'enum': return new rt.CompactTypeEnum(ty.max, Math.max(1, Math.ceil(bitLen(BigInt(ty.max)) / 8)));
    // A typed (ZKIR) leaf: its alignment (`alignedOfTyped`), the value checked on the way.
    case 'zkir': {
      const t = tyOf(ty.type);
      return { alignment: () => alignedOfTyped(t, defaultVal(t)).alignment, toValue: (v) => alignedOfTyped(t, valOfJs(t, v)).value };
    }
    default: throw new Error(`unknown type ${ty.kind}`);
  }
};

const widthOf = (ty) => (ty.kind === 'bytes' ? byteLimbs(ty.length) : ty.kind === 'zkir' ? encodedWidth(tyOf(ty.type)) : 1);

/** Field elements of a primitive JS value. */
const toFields = (ty, v) => {
  switch (ty.kind) {
    case 'bool': return [v ? 1n : 0n];
    case 'bytes': return bytesToLimbs(v, ty.length);
    // A typed leaf: `encodeVal` of the value (for bytes, 31 per element from the first byte on).
    case 'zkir': {
      const fs = encodeVal(valOfJs(tyOf(ty.type), v));
      if (fs === null) throw new rt.CompactError(`a ${ty.type} value has no encoding`);
      return fs;
    }
    default: return [BigInt(v)];
  }
};

/** Primitive JS value from field elements; `next()` yields them in order. */
const fromFields = (ty, next) => {
  switch (ty.kind) {
    case 'bool': return next() === 1n;
    case 'bytes': return limbsToBytes(Array.from({ length: byteLimbs(ty.length) }, next), ty.length);
    case 'enum': return Number(next());
    // A typed leaf: `decodeVal` of its `encodedWidth` elements.
    case 'zkir': {
      const t = tyOf(ty.type);
      const v = decodeVal(t, Array.from({ length: encodedWidth(t) }, next));
      if (v === null) throw new rt.CompactError(`not a ${ty.type} value`);
      return jsOfVal(v);
    }
    default: return next();
  }
};

const zeroLeaf = (ty) => {
  switch (ty.kind) {
    case 'bool': return false;
    case 'bytes': return new Uint8Array(ty.length);
    case 'enum': return 0;
    case 'zkir': return jsOfVal(defaultVal(tyOf(ty.type)));
    default: return 0n;
  }
};

// ---------------------------------------------------------------- shapes
//
// A shape describes a value at the circuit boundary. JS conventions follow
// Compact's: structs are objects, vectors and tuples are arrays, Field and Uint
// are bigints, Boolean is a boolean, Bytes is a Uint8Array, an enum is the
// number of its variant.

/** Flatten a JS value to its primitive leaves, in circuit order. */
function flatten(shape, v, out = []) {
  switch (shape.kind) {
    case 'struct': shape.fields.forEach((f, i) => flatten(f, v[shape.fieldNames[i]], out)); break;
    case 'tuple': shape.elems.forEach((e, i) => flatten(e, v[i], out)); break;
    case 'vector':
      if (v.length !== shape.length) throw new rt.CompactError(`expected a vector of length ${shape.length}`);
      for (let i = 0; i < shape.length; i++) flatten(shape.elem, v[i], out);
      break;
    default: out.push({ ty: shape, val: v });
  }
  return out;
}

/** Rebuild a JS value from primitive leaves; `leaf(ty)` yields each in order. */
function build(shape, leaf) {
  switch (shape.kind) {
    case 'struct': return Object.fromEntries(shape.fields.map((f, i) => [shape.fieldNames[i], build(f, leaf)]));
    case 'tuple': return shape.elems.map((e) => build(e, leaf));
    case 'vector': return Array.from({ length: shape.length }, () => build(shape.elem, leaf));
    default: return leaf(shape);
  }
}

// ---------------------------------------------------------------- type checks at the JS boundary
//
// Every value that crosses the JS API (circuit and constructor arguments,
// witness results) is checked against its declared shape before anything runs,
// exactly as compactc's generated module checks it (its `typeError` guards):
// the runtime's descriptors do not check (CompactTypeBytes pads a short array,
// nothing checks the JS type of a Field, Uint or Boolean). Each test below is
// the one compactc emits for the same Compact type, no stricter:
//   Field          typeof 'bigint', 0 <= x <= MAX_FIELD
//   Uint<0..m>     typeof 'bigint', 0 <= x <= m
//   Boolean        typeof 'boolean'
//   Bytes<n>       x.buffer instanceof ArrayBuffer, x.BYTES_PER_ELEMENT === 1, x.length === n
//   enum (max m)   typeof 'number', 0 <= x <= m
//   struct         typeof 'object' and every field (extra fields are ignored)
//   tuple, vector  Array.isArray, the length, every element
// A typed (ZKIR) leaf is checked by `valOfJs` (bigints below their modulus,
// points `{ x, y }` / `{ x, y, identity }`), its Bytes<n> as above.

// (A Uint8ClampedArray or Int8Array passes compactc's test but its runtime refuses it when
// it forms the proof data, before any state is kept: refused here as a Uint8Array is required.)
const isBytesOf = (v, n) =>
  v !== null && v !== undefined && v.buffer instanceof ArrayBuffer && v.BYTES_PER_ELEMENT === 1 && v.length === n
  && Object.prototype.toString.call(v) === '[object Uint8Array]';
const bigIn = (v, max) => typeof v === 'bigint' && v >= 0n && v <= max;

/** Whether a JS value is a value of `shape`, as compactc's generated module decides it. */
function conforms(shape, v) {
  switch (shape.kind) {
    case 'struct':
      return typeof v === 'object' && v !== null && shape.fields.every((f, i) => conforms(f, v[shape.fieldNames[i]]));
    case 'tuple':
      return Array.isArray(v) && v.length === shape.elems.length && shape.elems.every((e, i) => conforms(e, v[i]));
    case 'vector':
      return Array.isArray(v) && v.length === shape.length && v.every((x) => conforms(shape.elem, x));
    case 'field': return bigIn(v, MODULUS - 1n);
    case 'uint': return bigIn(v, BigInt(shape.max));
    case 'bool': return typeof v === 'boolean';
    case 'bytes': return isBytesOf(v, shape.length);
    case 'enum': return typeof v === 'number' && v >= 0 && v <= shape.max;
    case 'zkir': {
      const t = tyOf(shape.type);
      if (t.k === 'bytes' && !isBytesOf(v, t.n)) return false;
      try { valOfJs(t, v); return true; } catch { return false; }
    }
    default: throw new Error(`unknown type ${shape.kind}`);
  }
}

/** The Compact-like name of a shape, for messages. */
function shapeName(shape) {
  switch (shape.kind) {
    case 'struct': return `struct ${shape.name}<${shape.fields.map((f, i) => `${shape.fieldNames[i]}: ${shapeName(f)}`).join(', ')}>`;
    case 'tuple': return `[${shape.elems.map(shapeName).join(', ')}]`;
    case 'vector': return `Vector<${shape.length}, ${shapeName(shape.elem)}>`;
    case 'field': return 'Field';
    case 'uint': return `Uint<0..${BigInt(shape.max) + 1n}>`;
    case 'bool': return 'Boolean';
    case 'bytes': return `Bytes<${shape.length}>`;
    case 'enum': return `enum (0..${shape.max})`;
    case 'zkir': return shape.type;
    default: return shape.kind;
  }
}

const showJs = (v) => {
  try {
    return v instanceof Uint8Array ? `Uint8Array(${v.length}) [${Array.from(v.slice(0, 8))}${v.length > 8 ? ', …' : ''}]`
      : typeof v === 'bigint' ? `${v}n`
      : JSON.stringify(v, (_k, x) => (typeof x === 'bigint' ? `${x}n` : x instanceof Uint8Array ? `Uint8Array(${x.length})` : x)) ?? String(v);
  } catch { return String(v); }
};

/** Throws compactc's kind of error (a CompactError `type error: …`) unless `v` is a value of `shape`. */
function checkShape(shape, v, what) {
  if (!conforms(shape, v)) {
    throw new rt.CompactError(`type error: ${what}: expected value of type ${shapeName(shape)} but received ${showJs(v)}`);
  }
}

/** AlignedValue for primitive leaves. Going through the runtime's descriptors also type-checks them. */
const alignedOfLeaves = (leaves) => ({
  value: leaves.flatMap((l) => descriptor(l.ty).toValue(l.val)),
  alignment: leaves.flatMap((l) => descriptor(l.ty).alignment()),
});

/** AlignedValue of a value: as a transcript and as a ledger cell or key hold it (`Shape.aligns`). */
const alignedOfShape = (shape, v) => alignedOfLeaves(flatten(shape, v));
const fieldsOfLeaves = (leaves) => leaves.flatMap((l) => toFields(l.ty, l.val));

// ---------------------------------------------------------------- aligned values from the IR

const atomJson = (a) =>
  a.kind === 'bytes'
    ? { tag: 'atom', value: { tag: 'bytes', length: a.length } }
    : { tag: 'atom', value: { tag: a.kind } };

const atomWidth = (a) => (a.kind === 'bytes' ? Math.max(1, byteLimbs(a.length)) : 1);

/** AlignedValue for field elements under an alignment from the IR. */
function alignedOfFields(align, vals) {
  let k = 0;
  const value = align.map((a) => {
    const limbs = vals.slice(k, (k += atomWidth(a)));
    return a.kind === 'bytes' && a.length > 31
      ? stripTrailingZeros(limbsToBytes(limbs, a.length))
      : rt.bigIntToValue(limbs[0])[0];
  });
  return { value, alignment: align.map(atomJson) };
}

/** Field elements of an AlignedValue read back from the ledger. */
function fieldsOfAligned(align, value) {
  return align.flatMap((a, i) =>
    a.kind === 'bytes' && a.length > 31 ? bytesToLimbs(value[i], a.length) : [rt.valueToBigInt([value[i]])]);
}

const asDescriptor = (aligned) => ({ alignment: () => aligned.alignment, toValue: () => aligned.value });

// ---------------------------------------------------------------- the definition
//
// From here to "ledger view", the code mirrors the Lean definition of what the
// executor does, clause by clause:
//
//   Damp/IR/Semantics.lean   asBool, Expr.eval, Expr.evalList, Range.holds,
//                         ledgerGroups, bindInputs
//   Damp/Executor/Spec.lean    Exec.assign, Exec.blank, Exec.request, Exec.step,
//                         Exec.steps, Exec.run
//   Damp/Crypto/Prims.lean  persistentHash (the alignment parse)
//   Damp/IR/Impact.lean      Op.mapM, Op.encode
//
// A Lean `none` is a thrown `Failure`: the call fails. Evaluation order is the
// Lean order (left to right through each `do` block), so the first failure is
// the one Lean meets. Each case names the clause it mirrors; docs/executor.md
// has the full correspondence. `test/executor.sh` checks the two against each
// other, statement by statement.

/** A `none` of the Lean definition. */
class Failure extends Error {}
const fail = (reason) => { throw new Failure(reason); };

/** `Fr.ofInt`. */
const frOfInt = (i) => mod(BigInt(i));

/** `Zkir.frBits` and `Zkir.fitsBits x n = n < frBits && x.val < 2 ^ n`. */
const FR_BITS = 255;
const fitsBits = (x, n) => Number(n) < FR_BITS && x < 1n << BigInt(n);

/** `asBool`: 0 is false, 1 is true, anything else fails. */
const asBool = (x, what) => {
  if (x === 0n) return false;
  if (x === 1n) return true;
  return fail(`${what} is ${x}, neither 0 nor 1`);
};

// ---------------------------------------------------------------- hashes (the `Prims`)

/** `Prims.transientHash`: Poseidon over field elements, by the runtime. */
const transientHash = (xs) =>
  rt.transientHash(asDescriptor({ value: xs.map(fieldAtomValue), alignment: xs.map(() => atomJson({ kind: 'field' })) }), null);

const fieldAtomValue = (x) => rt.bigIntToValue(x)[0] ?? new Uint8Array(0);

/**
 * `Crypto.binaryRepr` as a parse: the atoms of an AlignedValue read from field
 * elements under `align`, or null where Lean's `parseAtom` gives `none`.
 * Surplus elements are ignored, as upstream.
 */
function parseAligned(align, xs) {
  const value = [];
  let k = 0;
  for (const a of align) {
    switch (a.kind) {
      // | .compress, _ => none
      case 'compress': return null;
      // | .field, [] => none | .field, f :: rest => some (leBytes 32 f.val, rest)
      case 'field':
        if (k >= xs.length) return null;
        value.push(fieldAtomValue(xs[k++]));
        break;
      // | .bytes n, repr => parseBytesAtom n repr
      case 'bytes': {
        const n = Number(a.length), stray = n % 31, chunks = Math.floor(n / 31);
        if (xs.length - k < chunks + (stray !== 0 ? 1 : 0)) return null;
        // The stray element holds the last `stray` bytes and must fit them;
        // then `chunks` elements below 2^248, most significant first.
        let x = 0n;
        if (stray !== 0) {
          const f = xs[k++];
          if (f >= 1n << BigInt(8 * stray)) return null;
          x = f;
        }
        for (let j = 0; j < chunks; j++) {
          const f = xs[k++];
          if (f >= 1n << LIMB) return null;
          x = (x << LIMB) | f;
        }
        const bytes = new Uint8Array(n);
        for (let i = 0; i < n; i++) { bytes[i] = Number(x & 0xffn); x >>= 8n; }
        value.push(stripTrailingZeros(bytes));
        break;
      }
      default: throw new Error(`unknown alignment atom ${a.kind}`);
    }
  }
  return { value, alignment: align.map(atomJson) };
}

/** `Prims.persistentHash` (`Crypto.persistentHash`): 32 bytes, or null when the elements do not fit. */
function persistentHash(align, xs) {
  const aligned = parseAligned(align, xs);
  if (aligned === null) return null;
  const digest = new Uint8Array(32);   // the runtime strips trailing zero bytes
  digest.set(rt.persistentHash(asDescriptor(aligned), null));
  return digest;
}

/** `Zkir.bytesToNatives`: 31 bytes per element, least significant first. */
function bytesToNatives(bs) {
  const le = (chunk) => chunk.reduceRight((acc, b) => acc * 256n + BigInt(b), 0n);
  if (bs.length <= 31) return [mod(le(bs))];
  return [mod(le(bs.slice(0, 31))), ...bytesToNatives(bs.slice(31))];
}

// ---------------------------------------------------------------- typed values (Zkir.Value)
//
// The typed IR (Damp/IR/Basic.lean `ZOp`, `UnpackOp`, `Ty.zkir`) works on
// `Zkir.Value`s (Damp/Zkir/Semantics.lean). A native element is a bigint, as
// everywhere else in this file; the other values are objects:
//
//   { t: 'bool', b }                    Value.bool
//   { t: 'byte', v }                    Value.byte (v a number)
//   { t: 'bytes', bs }                  Value.bytes (bs an array of numbers)
//   { t: 'point', c, x, y, id }         Value.point (c a curve name, x y bigints)
//   { t: 'ff', w, x }                   Value.ffield (w the type's name, e.g. 'Base<Secp256k1>')
//
// A type (`IrType`) is parsed from its .zkir spelling into
//   { k: 'native' } | { k: 'bool' } | { k: 'byte' } | { k: 'bytes', n }
//   | { k: 'point', c } | { k: 'ff', w, c, base }
// The concrete primitives are those of Damp/Crypto/Prims.lean (`prims`) and
// Damp/Crypto/Curves.lean. Where the runtime has the operation it is used;
// the rest follows the Lean definition. A Lean `none` is a `null` here, turned
// into a Failure by the caller.

const CURVES = ['Jubjub', 'Secp256k1', 'Secp256r1', 'Curve25519'];
const SW_CURVES = new Set(['Secp256k1', 'Secp256r1']);

/** `Curves.modulus`, by type name. */
const FF_MODULUS = {
  'Scalar<Jubjub>': 0x0e7db4ea6533afa906673b0101343b00a6682093ccc81082d0970e5ed6f72cb7n,
  'Base<Secp256k1>': 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2fn,
  'Scalar<Secp256k1>': 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141n,
  'Base<Secp256r1>': 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffffn,
  'Scalar<Secp256r1>': 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551n,
  'Base<Curve25519>': 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedn,
  'Scalar<Curve25519>': 0x1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3edn,
};

/** Parse an `IrType` from its .zkir spelling (`Zkir.IrType.toJson`). */
function parseType(s) {
  if (typeof s !== 'string') throw new Error(`not a ZKIR type: ${JSON.stringify(s)}`);
  if (s === 'Scalar<BLS12-381>') return { k: 'native' };
  if (s === 'Bool') return { k: 'bool' };
  if (s === 'Byte') return { k: 'byte' };
  let m = /^Bytes<(\d+)>$/.exec(s);
  if (m) return { k: 'bytes', n: Number(m[1]) };
  m = /^Point<(\w+)>$/.exec(s);
  if (m && CURVES.includes(m[1])) return { k: 'point', c: m[1] };
  m = /^(Base|Scalar)<(\w+)>$/.exec(s);
  if (m && Object.hasOwn(FF_MODULUS, s)) return { k: 'ff', w: s, c: m[2], base: m[1] === 'Base' };
  throw new Error(`unknown ZKIR type ${s}`);
}

const typeCache = new Map();
const tyOf = (s) => {
  if (!typeCache.has(s)) typeCache.set(s, parseType(s));
  return typeCache.get(s);
};
const isNativeType = (s) => tyOf(s).k === 'native';

/**
 * `IrType.encodedAlign` / `zkirEncodedAlign`: the alignment of a typed value in
 * a transcript, a ledger cell and a hash, under which its field form is
 * `encodeVal`. A Bytes<N> is one `bytes` atom per element (`bytesLimbSizes`: 31
 * bytes each, the last one the rest): the runtime reads a single `bytes N` atom
 * over 31 bytes most significant element first, `encode` has the first bytes
 * first.
 */
function encodedAlign(t) {
  const B = (length) => ({ kind: 'bytes', length });
  const F = { kind: 'field' };
  switch (t.k) {
    case 'native': return [F];
    case 'bool': case 'byte': return [B(1)];
    case 'bytes': {
      const out = [];
      for (let n = t.n; n > 0; n -= 31) out.push(B(Math.min(31, n)));
      return out;
    }
    case 'ff':
      if (t.w === 'Scalar<Jubjub>') return [F];
      return t.w === 'Scalar<Curve25519>' ? [B(26), B(7)] : [B(24), B(8)];
    case 'point':
      if (t.c === 'Jubjub') return [F, F];
      if (t.c === 'Curve25519') return [B(24), B(8), B(24), B(8)];
      return [B(24), B(8), B(24), B(8), F];
    default: throw new Error(`unknown type ${t.k}`);
  }
}

/** `IrType.encodedWidth`. */
const encodedWidth = (t) => (t.k === 'bytes' ? Math.max(1, Math.ceil(t.n / 31)) : encodedAlign(t).length);

/** `Zkir.maxBytesLen`: the longest byte string there is a type for. */
const MAX_BYTES_LEN = 1 << 24;

/** `IrType.valid`: `Bytes<N>` is a type for 1 ≤ N ≤ maxBytesLen only. */
const typeValid = (t) => t.k !== 'bytes' || (t.n > 0 && t.n <= MAX_BYTES_LEN);

/** `Value.defaultVal`. */
function defaultVal(t) {
  switch (t.k) {
    case 'native': return 0n;
    case 'bool': return { t: 'bool', b: false };
    case 'byte': return { t: 'byte', v: 0 };
    case 'bytes': return { t: 'bytes', bs: new Array(t.n).fill(0) };
    case 'point':
      return SW_CURVES.has(t.c) ? { t: 'point', c: t.c, x: 0n, y: 0n, id: true } : { t: 'point', c: t.c, x: 0n, y: 1n, id: false };
    case 'ff': return { t: 'ff', w: t.w, x: 0n };
    default: throw new Error(`unknown type ${t.k}`);
  }
}

/** `Value.typeMatches`. */
function typeMatches(t, v) {
  switch (t.k) {
    case 'native': return typeof v === 'bigint';
    case 'bool': return v?.t === 'bool';
    case 'byte': return v?.t === 'byte' && v.v < 256;
    case 'point': return v?.t === 'point' && v.c === t.c;
    case 'ff': return v?.t === 'ff' && v.w === t.w;
    case 'bytes': return t.n > 0 && v?.t === 'bytes' && v.bs.length === t.n;
    default: return false;
  }
}

/** Equality of values (Lean's `DecidableEq Value`). */
function valEq(a, b) {
  if (typeof a === 'bigint' || typeof b === 'bigint') return a === b;
  if (a.t !== b.t) return false;
  switch (a.t) {
    case 'bool': return a.b === b.b;
    case 'byte': return a.v === b.v;
    case 'bytes': return a.bs.length === b.bs.length && a.bs.every((x, i) => x === b.bs[i]);
    case 'point': return a.c === b.c && a.x === b.x && a.y === b.y && a.id === b.id;
    case 'ff': return a.w === b.w && a.x === b.x;
    default: return false;
  }
}

const showVal = (v) => {
  if (typeof v === 'bigint') return `${v}`;
  switch (v.t) {
    case 'bool': return `${v.b}`;
    case 'byte': return `byte ${v.v}`;
    case 'bytes': return `bytes[${v.bs.length}] ${Buffer.from(v.bs).toString('hex')}`;
    case 'point': return `Point<${v.c}>(${v.x}, ${v.y}${v.id ? ', identity' : ''})`;
    case 'ff': return `${v.w} ${v.x}`;
    default: return '?';
  }
};
const kindOf = (v) => (typeof v === 'bigint' ? 'native' : v.t === 'point' ? `Point<${v.c}>` : v.t === 'ff' ? v.w : v.t);

// ---- modular arithmetic (Curves.madd, msub, mneg, mmul, minv, mpow)

const modp = (p, a) => ((a % p) + p) % p;
const mneg = (p, a) => { const r = modp(p, a); return r === 0n ? 0n : p - r; };
function mpow(p, b, e) {
  if (p <= 1n) return 0n;
  let r = 1n; b = modp(p, b);
  for (; e > 0n; e >>= 1n) { if (e & 1n) r = (r * b) % p; b = (b * b) % p; }
  return r;
}
const minv = (p, a) => (modp(p, a) === 0n ? null : mpow(p, a, p - 2n));

/** `Curves.msqrt`: a square root of `a` modulo the prime `p` (Tonelli–Shanks), or null if there is none. */
function msqrt(p, a) {
  const n = modp(p, a);
  if (n === 0n) return 0n;
  if (mpow(p, n, (p - 1n) / 2n) !== 1n) return null;
  if (p % 4n === 3n) return mpow(p, n, (p + 1n) / 4n);
  let q = p - 1n, s = 0n;
  while (q % 2n === 0n) { q /= 2n; s++; }
  let z = 2n;
  while (mpow(p, z, (p - 1n) / 2n) !== p - 1n) z++;
  let m = s, c = mpow(p, z, q), t = mpow(p, n, q), r = mpow(p, n, (q + 1n) / 2n);
  while (t !== 1n) {
    let i = 0n;
    for (let tt = t; tt !== 1n; tt = (tt * tt) % p) i++;
    const b = mpow(p, c, 1n << (m - i - 1n));
    m = i; c = (b * b) % p; t = (t * c) % p; r = (r * b) % p;
  }
  return r;
}

// ---- curve parameters (Curves.swParams, jubjubParams, curve25519Params)

const SW = {
  Secp256k1: { p: FF_MODULUS['Base<Secp256k1>'], a: 0n, b: 7n },
  Secp256r1: {
    p: FF_MODULUS['Base<Secp256r1>'], a: FF_MODULUS['Base<Secp256r1>'] - 3n,
    b: 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604bn,
  },
};
const ED = {
  Jubjub: { p: MODULUS, d: 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1n, r: FF_MODULUS['Scalar<Jubjub>'] },
  Curve25519: {
    p: FF_MODULUS['Base<Curve25519>'], d: 37095705934669439343138083508754565189542113879843219016388785533085940283555n,
    r: FF_MODULUS['Scalar<Curve25519>'],
  },
};

/** `swOnCurve pm x y false`. */
const swOnCurve = ({ p, a, b }, x, y) => x < p && y < p && (y * y) % p === modp(p, x * x * x + a * x + b);

/** `edOnCurve` (twisted Edwards, a = -1). */
const edOnCurve = ({ p, d }, x, y) => {
  if (!(x < p && y < p)) return false;
  const x2 = (x * x) % p, y2 = (y * y) % p;
  return modp(p, y2 - x2) === modp(p, 1n + d * ((x2 * y2) % p));
};

/** `edAdd`: the twisted Edwards addition, as Curves.lean writes it. */
function edAdd({ p, d }, [x1, y1], [x2, y2]) {
  const t = (d * ((x1 * x2 % p) * (y1 * y2 % p) % p)) % p;
  const dx = minv(p, 1n + t), dy = minv(p, 1n - t);
  if (dx === null || dy === null) return null;
  return [((x1 * y2 + y1 * x2) % p) * dx % p, ((y1 * y2 + x1 * x2) % p) * dy % p];
}

/** `edMul`: double and add, from the identity (0, 1). */
function edMul(pm, pt, s) {
  let acc = [0n, 1n], base = pt;
  for (let k = s; k > 0n; k >>= 1n) {
    if (k & 1n) { acc = edAdd(pm, acc, base); if (acc === null) return null; }
    base = edAdd(pm, base, base);
    if (base === null) return null;
  }
  return acc;
}

/**
 * `edInSubgroup`: on the curve, and sent to the identity by the order `r` of
 * the prime-order subgroup. Lean's `edMul pm (x, y) pm.r == some (0, 1)`,
 * computed in projective coordinates (the same group law, no inversions).
 */
function edInSubgroup(pm, x, y) {
  if (!edOnCurve(pm, x, y)) return false;
  const { p, d, r } = pm;
  const add = ([X1, Y1, Z1], [X2, Y2, Z2]) => {
    const A = (Z1 * Z2) % p, B = (A * A) % p, C = (X1 * X2) % p, D = (Y1 * Y2) % p;
    const E = (d * ((C * D) % p)) % p, F = modp(p, B - E), G = (B + E) % p;
    return [(A * F % p) * modp(p, (X1 + Y1) * (X2 + Y2) - C - D) % p, (A * G % p) * ((D + C) % p) % p, (F * G) % p];
  };
  let acc = [0n, 1n, 1n], base = [x, y, 1n];
  for (let k = r; k > 0n; k >>= 1n) { if (k & 1n) acc = add(acc, base); base = add(base, base); }
  return acc[0] === 0n && acc[1] === acc[2];
}

const point = (c, x, y, id = false) => ({ t: 'point', c, x, y, id });
const ff = (w, x) => ({ t: 'ff', w, x });
const ffBase = (c) => `Base<${c}>`;
const ffScalar = (c) => `Scalar<${c}>`;

/** A runtime point (`{x, y}` or `{x, y, identity}`) as a Value. */
const pointOfRt = (c, q) => (SW_CURVES.has(c) && q.identity ? point(c, 0n, 0n, true) : point(c, q.x, q.y, false));
const rtOfPoint = (v) => (SW_CURVES.has(v.c) ? { x: v.x, y: v.y, identity: v.id } : { x: v.x, y: v.y });

/** The runtime's arithmetic for each foreign curve, where it has it. */
const RT_CURVE = {
  Secp256k1: { add: rt.secp256k1Add, mul: rt.secp256k1Mul, gen: rt.secp256k1MulGenerator },
  Secp256r1: { add: rt.secp256r1Add, mul: rt.secp256r1Mul, gen: rt.secp256r1MulGenerator },
  Curve25519: { add: rt.curve25519Add, mul: rt.curve25519Mul, gen: rt.curve25519MulGenerator },
};

/** The runtime's foreign-field arithmetic, by type name. */
const RT_FF = {};
for (const c of ['Secp256k1', 'Secp256r1', 'Curve25519']) {
  const lc = c.charAt(0).toLowerCase() + c.slice(1);
  for (const [k, w] of [['Base', ffBase(c)], ['Scalar', ffScalar(c)]]) {
    RT_FF[w] = { add: rt[`${lc}${k}Add`], mul: rt[`${lc}${k}Mul`], neg: rt[`${lc}${k}Neg`], inv: rt[`${lc}${k}Inv`] };
  }
}

/** `Curves.ecAdd`. Jubjub follows the Lean formula; the foreign curves go through the runtime. */
function ecAdd(a, b) {
  if (a.c === 'Jubjub') {
    const r = edAdd(ED.Jubjub, [a.x, a.y], [b.x, b.y]);
    return r && point('Jubjub', r[0], r[1]);
  }
  return pointOfRt(a.c, RT_CURVE[a.c].add(rtOfPoint(a), rtOfPoint(b)));
}

/** `Curves.ecNeg`. */
function ecNeg(a) {
  if (a.c === 'Jubjub' || a.c === 'Curve25519') return point(a.c, mneg(ED[a.c].p, a.x), a.y);
  return a.id ? point(a.c, 0n, 0n, true) : point(a.c, a.x, mneg(SW[a.c].p, a.y));
}

/** `Curves.ecMul`: the scalar must be of the point's curve. */
function ecMul(a, s) {
  if (s?.t !== 'ff' || s.w !== ffScalar(a.c)) return null;
  if (a.c === 'Jubjub') {
    const r = edMul(ED.Jubjub, [a.x, a.y], s.x);
    return r && point('Jubjub', r[0], r[1]);
  }
  return pointOfRt(a.c, RT_CURVE[a.c].mul(rtOfPoint(a), s.x));
}

/** `Curves.ecMulGen`. */
function ecMulGen(c, s) {
  if (c === 'Jubjub') return pointOfRt(c, rt.ecMulGenerator(s.x));
  return pointOfRt(c, RT_CURVE[c].gen(s.x));
}

/** `Curves.hashToCurve`, by the runtime: its hash of field atoms is over the elements themselves. */
function hashToCurve(xs) {
  const q = rt.hashToCurve(asDescriptor({ value: xs.map(fieldAtomValue), alignment: xs.map(() => atomJson({ kind: 'field' })) }), null);
  return point('Jubjub', q.x, q.y);
}

/** `Curves.fromCoords`: a point of Jubjub or Curve25519 must be in the prime-order subgroup. */
function fromCoords(c, vx, vy) {
  if (c === 'Jubjub') return edInSubgroup(ED.Jubjub, vx, vy) ? point(c, vx, vy) : null;
  if (vx.w !== ffBase(c) || vy.w !== ffBase(c)) return null;
  if (c === 'Curve25519') return edInSubgroup(ED.Curve25519, vx.x, vy.x) ? point(c, vx.x, vy.x) : null;
  return swOnCurve(SW[c], vx.x, vy.x) ? point(c, vx.x, vy.x) : null;
}

/** `Curves.intoCoords`. */
function intoCoords(v) {
  if (v?.t !== 'point') return null;
  if (v.c === 'Jubjub') return [mod(v.x), mod(v.y)];
  if (v.id && SW_CURVES.has(v.c)) return null;
  return [ff(ffBase(v.c), v.x), ff(ffBase(v.c), v.y)];
}

/** `ffAdd`, `ffMul`, `ffNeg`, `ffInv`: the runtime's, except for Scalar<Jubjub>, which it lacks. */
function ffOp(op, w, a, b) {
  const p = FF_MODULUS[w];
  if (w === 'Scalar<Jubjub>') {
    switch (op) {
      case 'add': return (a + b) % p;
      case 'mul': return (a * b) % p;
      case 'neg': return mneg(p, a);
      default: return minv(p, a);
    }
  }
  if (op === 'inv' && modp(p, a) === 0n) return null;
  return op === 'neg' || op === 'inv' ? RT_FF[w][op](a) : RT_FF[w][op](a, b);
}

// ---- encoding (Curves.encodeValue / decodeValue, Zkir.encodeVal / decodeVal)

const foreignShift = (w) => (w === 'Scalar<Curve25519>' ? 204n : 192n);

/** `encodeForeign`: value minus one (0 as p − 1), low `shift` bits then the rest. */
function encodeForeign(w, v) {
  const p = FF_MODULUS[w], sh = foreignShift(w);
  const vr = v % p;
  const v1 = vr === 0n ? p - 1n : vr - 1n;
  return [v1 & ((1n << sh) - 1n), v1 >> sh];
}

/** `decodeForeign`. */
function decodeForeign(w, lo, hi) {
  const p = FF_MODULUS[w], sh = foreignShift(w);
  if (lo >= 1n << sh) return null;
  const v1 = (hi << sh) + lo;
  if (v1 >= p) return null;
  return v1 === p - 1n ? 0n : v1 + 1n;
}

/** `Zkir.nativesToBytes`: `len` bytes from 31-byte limbs, least significant limb first. */
function nativesToBytes(len, xs) {
  if (len === 0 && xs.length === 0) return [];
  const out = [];
  for (let i = 0; i < xs.length; i++) {
    const x = xs[i];
    if (i === xs.length - 1) {
      if (!(len > 0 && len <= 31 && x < 1n << BigInt(8 * len))) return null;
      for (let j = 0; j < len; j++) out.push(Number((x >> BigInt(8 * j)) & 0xffn));
      return out;
    }
    if (!(len > 31 && x < 1n << 248n)) return null;
    for (let j = 0; j < 31; j++) out.push(Number((x >> BigInt(8 * j)) & 0xffn));
    len -= 31;
  }
  return null;   // no limbs for a nonzero length
}

/** `Zkir.bytesOfNatives`: `nativesToBytes`, for a length there is a type for. */
const bytesOfNatives = (len, xs) => (len > 0 && len <= MAX_BYTES_LEN ? nativesToBytes(len, xs) : null);

/** `Zkir.encodeVal` (with `Curves.encodeValue`): null where Lean has `none`. */
function encodeVal(v) {
  if (typeof v === 'bigint') return [v];
  switch (v.t) {
    case 'bool': return [v.b ? 1n : 0n];
    case 'byte': return v.v < 256 ? [BigInt(v.v)] : null;
    case 'bytes': return v.bs.length === 0 ? null : bytesToNatives(v.bs);
    case 'ff':
      if (v.w === 'Scalar<Jubjub>') return [mod(v.x)];
      return encodeForeign(v.w, v.x);
    case 'point':
      if (v.c === 'Jubjub') return [mod(v.x), mod(v.y)];
      if (v.c === 'Curve25519') return [...encodeForeign(ffBase(v.c), v.x), ...encodeForeign(ffBase(v.c), v.y)];
      return [...encodeForeign(ffBase(v.c), v.id ? 0n : v.x), ...encodeForeign(ffBase(v.c), v.id ? 0n : v.y), v.id ? 1n : 0n];
    default: return null;
  }
}

/** `Zkir.decodeVal` (with `Curves.decodeValue`): null where Lean has `none`. */
function decodeVal(t, xs) {
  switch (t.k) {
    case 'native': return xs.length === 1 ? xs[0] : null;
    case 'bool': return xs.length === 1 && (xs[0] === 0n || xs[0] === 1n) ? { t: 'bool', b: xs[0] === 1n } : null;
    case 'byte': return xs.length === 1 && xs[0] < 256n ? { t: 'byte', v: Number(xs[0]) } : null;
    case 'bytes': {
      const bs = bytesOfNatives(t.n, xs);
      return bs && { t: 'bytes', bs };
    }
    case 'ff': {
      if (t.w === 'Scalar<Jubjub>') return xs.length === 1 && xs[0] < FF_MODULUS[t.w] ? ff(t.w, xs[0]) : null;
      if (xs.length !== 2) return null;
      const x = decodeForeign(t.w, xs[0], xs[1]);
      return x === null ? null : ff(t.w, x);
    }
    case 'point': {
      if (t.c === 'Jubjub') return xs.length === 2 && edInSubgroup(ED.Jubjub, xs[0], xs[1]) ? point('Jubjub', xs[0], xs[1]) : null;
      const w = ffBase(t.c);
      if (t.c === 'Curve25519') {
        if (xs.length !== 4) return null;
        const x = decodeForeign(w, xs[0], xs[1]), y = decodeForeign(w, xs[2], xs[3]);
        return x !== null && y !== null && edInSubgroup(ED.Curve25519, x, y) ? point(t.c, x, y) : null;
      }
      if (xs.length !== 5) return null;
      const x = decodeForeign(w, xs[0], xs[1]), y = decodeForeign(w, xs[2], xs[3]);
      if (x === null || y === null) return null;
      if (xs[4] === 1n) return x === 0n && y === 0n ? point(t.c, 0n, 0n, true) : null;
      if (xs[4] === 0n) return swOnCurve(SW[t.c], x, y) ? point(t.c, x, y) : null;
      return null;
    }
    default: return null;
  }
}

const leBytes32 = (n) => Array.from({ length: 32 }, (_, i) => Number((n >> BigInt(8 * i)) & 0xffn));
const leVal = (bs) => bs.reduceRight((acc, b) => acc * 256n + BigInt(b), 0n);

/**
 * `Curves.toBytesVal`: the 32 little-endian bytes of a native or field value;
 * a point in compressed form: on Jubjub and Curve25519 the 32 little-endian
 * bytes of `y` with the parity of `x` in the top bit, on Secp256k1 and
 * Secp256r1 the 33 bytes of SEC1 (02 or 03 by the parity of `y`, then `x`
 * big-endian), the identity being 33 zero bytes.
 */
function toBytesVal(v) {
  if (typeof v === 'bigint') return leBytes32(v);
  if (v.t === 'ff') return leBytes32(v.x);
  if (v.t !== 'point') return null;
  if (!SW_CURVES.has(v.c)) return leBytes32(v.y + ((v.x % 2n) << 255n));
  return v.id ? new Array(33).fill(0) : [2 + Number(v.y % 2n), ...leBytes32(v.x).reverse()];
}

/** `edDecompress`: the point with the `y` and the parity of `x` the bytes give, if there is one. */
function edDecompress(c, bs) {
  const pm = ED[c], { p, d } = pm;
  const n = leVal(bs);
  const y = n % (1n << 255n);
  const y2 = (y * y) % p;
  const den = minv(p, 1n + d * y2);
  if (den === null) return null;
  let x = msqrt(p, modp(p, y2 - 1n) * den);
  if (x === null) return null;
  if (x % 2n !== (n >> 255n) % 2n) x = mneg(p, x);
  return edInSubgroup(pm, x, y) ? point(c, x, y) : null;
}

/** `swDecompress`: the point with the `x` and the parity of `y` the bytes give, if there is one; the identity for 33 zero bytes. */
function swDecompress(c, bs) {
  if (bs.length === 33 && bs.every((b) => b === 0)) return point(c, 0n, 0n, true);
  const pm = SW[c], { p } = pm;
  const x = leVal(bs.slice(1).reverse());
  let y = msqrt(p, x * x * x + pm.a * x + pm.b);
  if (y === null) return null;
  if (y % 2n !== BigInt(bs[0] ?? 0) % 2n) y = mneg(p, y);
  return swOnCurve(pm, x, y) ? point(c, x, y) : null;
}

/**
 * `Curves.fromBytesVal`. For a field type: the little-endian value of the
 * bytes, reduced. For a point type: the point whose compressed form
 * (`toBytesVal`) is exactly these bytes; the candidate is kept only if it
 * encodes back to them.
 */
function fromBytesVal(t, bs) {
  if (t.k === 'native') return mod(leVal(bs));
  if (t.k === 'ff') return ff(t.w, leVal(bs) % FF_MODULUS[t.w]);
  if (t.k !== 'point') return null;
  const cand = SW_CURVES.has(t.c) ? swDecompress(t.c, bs) : edDecompress(t.c, bs);
  if (cand === null) return null;
  const back = toBytesVal(cand);
  return back.length === bs.length && back.every((b, i) => b === bs[i]) ? cand : null;
}

/** `Zkir.toBytes32`: `to_bytes`, when that gives exactly 32 bytes. */
function toBytes32(v) {
  const bs = toBytesVal(v);
  return bs !== null && bs.length === 32 ? bs : null;
}

/** `Zkir.bytes32OfLowHigh`: 31 bytes of `lo` then one of `hi`, both read through `toBytes32` unless native. */
function bytes32OfLowHigh(lo, hi) {
  if (typeof lo === 'bigint' && typeof hi === 'bigint') return nativesToBytes(32, [lo, hi]);
  const l = toBytes32(lo), h = toBytes32(hi);
  if (l === null || h === null) return null;
  return l[31] === 0 && h.slice(1).every((b) => b === 0) ? [...l.slice(0, 31), h[0]] : null;
}

/** `Prims.keccak256` / `Prims.sha512` / `Prims.persistentHash`: the digest bytes, or null when the elements do not fit. */
function byteHash(kind, align, xs) {
  if (kind === 'persistent') {
    const d = persistentHash(align, xs);
    return d && Array.from(d);
  }
  const aligned = parseAligned(align, xs);
  if (aligned === null) return null;
  const f = kind === 'keccak256' ? rt.keccak256 : kind === 'sha512' ? rt.sha512 : null;
  if (f === null) throw new Error(`unknown byte hash ${kind}`);
  return Array.from(f(asDescriptor(aligned), null));
}

// ---- ZOp.eval, UnpackOp.eval (Damp/IR/Semantics.lean)

/** `asNatives`. */
const asNatives = (vs) => (vs.every((v) => typeof v === 'bigint') ? vs : null);

/** `runBoolValOp`. */
function boolOp(f, vs) {
  if (vs.length === 0 || !vs.every((v) => v?.t === 'bool')) return null;
  return { t: 'bool', b: vs.slice(1).reduce((acc, v) => f(acc, v.b), vs[0].b) };
}

/** `ZOp.eval`: the value, or null where Lean has `none`. */
function evalZop(op, vs) {
  const n = vs.length;
  const nat = (v) => (typeof v === 'bigint' ? v : null);
  const bytesArg = () => (n === 1 && vs[0]?.t === 'bytes' ? vs[0].bs : null);
  switch (op.kind) {
    case 'copy': return n === 1 ? vs[0] : null;
    case 'loadConstant': {
      if (n !== 0) return null;
      const t = tyOf(op.type);
      if (!typeValid(t) || op.encoding.length !== encodedWidth(t)) return null;
      const v = decodeVal(t, op.encoding.map(frOfInt));
      return v !== null && typeMatches(t, v) ? v : null;
    }
    case 'condSelect': {
      if (n !== 3) return null;
      const c = nat(vs[0]);
      if (c === null || (c !== 0n && c !== 1n)) return null;
      const [x, y] = [vs[1], vs[2]];
      if (typeof x === 'bigint' && typeof y === 'bigint') return c === 1n ? x : y;
      if (typeof x === 'bigint' || typeof y === 'bigint' || x.t !== y.t) return null;
      // `selectVal`: two values of one type; for byte strings that includes the length
      if (x.t === 'bool' || x.t === 'byte') return c === 1n ? x : y;
      if (x.t === 'bytes') return x.bs.length === y.bs.length ? (c === 1n ? x : y) : null;
      if (x.t === 'point') return x.c === y.c ? (c === 1n ? x : y) : null;
      if (x.t === 'ff') return x.w === y.w ? (c === 1n ? x : y) : null;
      return null;
    }
    case 'testEq': {
      if (n !== 2) return null;
      const [x, y] = vs;
      if (typeof x === 'bigint' || typeof y === 'bigint') return typeof x === typeof y ? (x === y ? 1n : 0n) : null;
      // `testEqVal`: byte strings of different lengths are compared too (and differ)
      if (x.t !== y.t) return null;
      if (x.t === 'point' && x.c !== y.c) return null;
      if (x.t === 'ff' && x.w !== y.w) return null;
      return valEq(x, y) ? 1n : 0n;
    }
    case 'add': {
      if (n !== 2) return null;
      const [x, y] = vs;
      if (typeof x === 'bigint' && typeof y === 'bigint') return mod(x + y);
      if (x?.t === 'point' && y?.t === 'point') return x.c === y.c ? ecAdd(x, y) : null;
      if (x?.t === 'ff' && y?.t === 'ff') return x.w === y.w ? ff(x.w, ffOp('add', x.w, x.x, y.x)) : null;
      return null;
    }
    case 'mul': {
      if (n !== 2) return null;
      const [x, y] = vs;
      if (typeof x === 'bigint' && typeof y === 'bigint') return mod(x * y);
      if (x?.t === 'ff' && y?.t === 'ff') return x.w === y.w ? ff(x.w, ffOp('mul', x.w, x.x, y.x)) : null;
      return null;
    }
    case 'neg': {
      if (n !== 1) return null;
      const x = vs[0];
      if (typeof x === 'bigint') return mod(-x);
      if (x.t === 'bool') return { t: 'bool', b: !x.b };
      if (x.t === 'point') return ecNeg(x);
      if (x.t === 'ff') return ff(x.w, ffOp('neg', x.w, x.x));
      return null;
    }
    case 'inv': {
      if (n !== 1) return null;
      const x = vs[0];
      if (typeof x === 'bigint') return x === 0n ? null : mpow(MODULUS, x, MODULUS - 2n);
      if (x.t === 'ff') { const r = ffOp('inv', x.w, x.x); return r === null ? null : ff(x.w, r); }
      return null;
    }
    case 'not': {
      if (n !== 1) return null;
      const c = nat(vs[0]);
      return c === 0n ? 1n : c === 1n ? 0n : null;
    }
    case 'reconstituteField': {
      if (n !== 2) return null;
      const d = nat(vs[0]), m = nat(vs[1]);
      if (d === null || m === null) return null;
      const bits = BigInt(op.bits);
      // `reconstitute`: 1 ≤ bits ≤ 248
      if (op.bits > 0 && op.bits <= 248 && m < 1n << bits && (d << bits) + m < MODULUS) return (d << bits) + m;
      return null;
    }
    case 'byteHash': {
      const xs = asNatives(vs);
      if (xs === null) return null;
      const d = byteHash(op.hash, op.align, xs);
      return d && { t: 'bytes', bs: d };
    }
    case 'bytesFromNatives': {
      const xs = asNatives(vs);
      if (xs === null) return null;
      const bs = bytesOfNatives(op.length, xs);
      return bs && { t: 'bytes', bs };
    }
    case 'toBytes':
    case 'intoBytes32': {
      if (n !== 1) return null;
      const bs = op.kind === 'toBytes' ? toBytesVal(vs[0]) : toBytes32(vs[0]);
      return bs && { t: 'bytes', bs };
    }
    case 'fromBytes':
    case 'fromBytes32': {
      const bs = bytesArg();
      const t = tyOf(op.type);
      if (bs === null || t.k === 'bytes') return null;
      if (op.kind === 'fromBytes32' && bs.length !== 32) return null;
      return fromBytesVal(t, bs);
    }
    case 'reverseBytes':
    case 'reverse': {
      const bs = bytesArg();
      return bs && { t: 'bytes', bs: [...bs].reverse() };
    }
    case 'bytes32FromLowHigh': {
      if (n !== 2) return null;
      const bs = bytes32OfLowHigh(vs[0], vs[1]);
      return bs && { t: 'bytes', bs };
    }
    case 'slice': {
      const bs = bytesArg();
      if (bs === null || !(op.length > 0 && op.start + op.length <= bs.length)) return null;
      return { t: 'bytes', bs: bs.slice(op.start, op.start + op.length) };
    }
    case 'nth': {
      const bs = bytesArg();
      return bs !== null && op.index < bs.length ? { t: 'byte', v: bs[op.index] } : null;
    }
    case 'concat': {
      if (n === 0) return null;
      const out = [];
      for (const v of vs) {
        if (v?.t === 'byte') out.push(v.v);
        else if (v?.t === 'bytes') for (const b of v.bs) out.push(b);
        else return null;
      }
      return out.length <= MAX_BYTES_LEN ? { t: 'bytes', bs: out } : null;   // `bytesWithin`
    }
    case 'boolAnd': return boolOp((a, b) => a && b, vs);
    case 'boolOr': return boolOp((a, b) => a || b, vs);
    case 'boolXor': return boolOp((a, b) => a !== b, vs);
    case 'ecMul': return n === 2 && vs[0]?.t === 'point' ? ecMul(vs[0], vs[1]) : null;
    case 'ecMulGen': {
      if (n !== 1 || vs[0]?.t !== 'ff') return null;
      const t = tyOf(vs[0].w);
      return t.base ? null : ecMulGen(t.c, vs[0]);   // `curveOfScalar?`
    }
    case 'hashToCurve': {
      const xs = asNatives(vs);
      return xs && hashToCurve(xs);
    }
    case 'fromCoords': {
      if (n !== 2) return null;
      const [x, y] = vs;
      if (typeof x === 'bigint' && typeof y === 'bigint') return fromCoords('Jubjub', x, y);
      if (x?.t === 'ff' && y?.t === 'ff' && x.w === y.w) {
        const t = tyOf(x.w);
        return t.base ? fromCoords(t.c, x, y) : null;   // `curveOfBase?`
      }
      return null;
    }
    case 'jubjubScalarFromNative': {
      const x = n === 1 ? nat(vs[0]) : null;
      return x === null ? null : ff('Scalar<Jubjub>', x % FF_MODULUS['Scalar<Jubjub>']);
    }
    default: throw new Error(`unknown zop ${op.kind}`);
  }
}

/** `UnpackOp.eval`: the values, or null where Lean has `none`. */
function evalUnpack(op, v) {
  switch (op) {
    case 'encode': return encodeVal(v);
    case 'bytesIntoNatives': return v?.t === 'bytes' ? bytesToNatives(v.bs) : null;
    case 'bytes32IntoLowHigh': return v?.t === 'bytes' && v.bs.length === 32 ? bytesToNatives(v.bs) : null;
    case 'intoCoords': return intoCoords(v);
    default: throw new Error(`unknown unpack op ${op}`);
  }
}

// ---- typed values at the boundary
//
// The JS form of a typed value is the one compactc's module uses for the same
// Compact type (compact-runtime 0.21.0): Scalar<BLS12-381>, scalars and base
// field elements are bigints, Bool a boolean, Bytes<N> a Uint8Array, a Jubjub
// or Curve25519 point `{ x, y }`, a Secp256k1 / Secp256r1 point
// `{ x, y, identity }`. Byte (no Compact type of its own) is a bigint, as a
// Uint<8> is.

const isBig = (x) => typeof x === 'bigint';

/** A typed value from its JS form; throws (a CompactError) when it is not one of the type. */
function valOfJs(t, js) {
  const bad = (what) => { throw new rt.CompactError(`expected ${what}, received ${typeof js === 'bigint' ? `${js}n` : JSON.stringify(js, (_k, x) => (typeof x === 'bigint' ? `${x}n` : x))}`); };
  const inField = (x, p) => isBig(x) && x >= 0n && x < p;
  switch (t.k) {
    case 'native': return inField(js, MODULUS) ? js : bad('a field element (bigint)');
    case 'bool': return typeof js === 'boolean' ? { t: 'bool', b: js } : bad('a boolean');
    case 'byte': return inField(js, 256n) ? { t: 'byte', v: Number(js) } : bad('a byte (bigint 0..255)');
    case 'bytes':
      if (t.n === 0) return bad('a value of Bytes<0>, which has none');
      return js instanceof Uint8Array && js.length === t.n ? { t: 'bytes', bs: Array.from(js) } : bad(`a Uint8Array of length ${t.n}`);
    case 'ff': return inField(js, FF_MODULUS[t.w]) ? ff(t.w, js) : bad(`a ${t.w} (bigint below its modulus)`);
    case 'point': {
      const p = t.c === 'Jubjub' ? MODULUS : SW_CURVES.has(t.c) ? SW[t.c].p : ED.Curve25519.p;
      if (typeof js !== 'object' || js === null || !inField(js.x, p) || !inField(js.y, p)) return bad(`a Point<${t.c}>`);
      if (SW_CURVES.has(t.c)) {
        if (typeof js.identity !== 'boolean') return bad(`a Point<${t.c}> ({ x, y, identity })`);
        return js.identity ? point(t.c, 0n, 0n, true) : point(t.c, js.x, js.y);
      }
      return point(t.c, js.x, js.y);
    }
    default: throw new Error(`unknown type ${t.k}`);
  }
}

/** The JS form of a typed value. */
function jsOfVal(v) {
  if (typeof v === 'bigint') return v;
  switch (v.t) {
    case 'bool': return v.b;
    case 'byte': return BigInt(v.v);
    case 'bytes': return Uint8Array.from(v.bs);
    case 'ff': return v.x;
    case 'point': return SW_CURVES.has(v.c) ? { x: v.x, y: v.y, identity: v.id } : { x: v.x, y: v.y };
    default: throw new Error(`unknown value ${v.t}`);
  }
}

/**
 * AlignedValue of a typed leaf, in a transcript (inputs, outputs, witness
 * results) and in a ledger cell or key alike: its encoding under
 * `encodedAlign`, so that the runtime's field form of it is exactly
 * `encodeVal` (the runtime's own descriptors give the same alignment for every
 * curve type; a Bytes<N> over 31 bytes is one atom per element where the
 * runtime's Bytes<N> descriptor has a single one).
 */
function alignedOfTyped(t, v) {
  const fs = encodeVal(v);
  if (fs === null) throw new rt.CompactError(`${showVal(v)} has no encoding`);
  return alignedOfFields(encodedAlign(t), fs);
}

/** A typed leaf read back from the atoms of a ledger cell (taken from the front of `atoms`). */
function typedOfAtoms(t, atoms) {
  const align = encodedAlign(t);
  if (atoms.length < align.length) throw new rt.CompactError(`expected ${typeName(t)}`);
  const mine = atoms.splice(0, align.length);
  const v = decodeVal(t, mine.map((a) => rt.valueToBigInt([a])));
  if (v === null) throw new rt.CompactError(`expected ${typeName(t)}`);
  return jsOfVal(v);
}

const typeName = (t) =>
  t.k === 'native' ? 'Scalar<BLS12-381>' : t.k === 'bool' ? 'Bool' : t.k === 'byte' ? 'Byte' : t.k === 'bytes' ? `Bytes<${t.n}>`
    : t.k === 'point' ? `Point<${t.c}>` : t.w;

/** Internals of the typed layer, for tests. */
export const typed = {
  parseType, encodedAlign, encodedWidth, defaultVal, typeMatches, valEq, encodeVal, decodeVal,
  evalZop, evalUnpack, valOfJs, jsOfVal, alignedOfTyped, nativesToBytes, bytesToNatives, edAdd, edMul, edInSubgroup, msqrt,
  ED, SW, FF_MODULUS, MAX_BYTES_LEN,
};

// ---------------------------------------------------------------- Expr.eval

function evalExpr(e, env) {
  switch (e.kind) {
    // | .var v => some (env v)          (the environment starts as `fun _ => 0`)
    //   (`Expr.eval` is `evalVal` then `asNative`: a typed value fails here)
    case 'var': {
      const x = env.get(e.var) ?? 0n;
      return typeof x === 'bigint' ? x : fail(`variable ${e.var} holds ${showVal(x)}, not a native field element`);
    }
    // | .const c => some (Fr.ofInt c)
    case 'const': return frOfInt(e.value);
    // | .invalid _ => none
    case 'invalid': return fail(`invalid expression (${e.msg})`);
    // | .disclose e => e.eval   (not exported: Export.expr writes `e` itself)
    // | .add a b => do let x ← a.eval; let y ← b.eval; pure (x + y)
    case 'add': { const x = evalExpr(e.a, env); const y = evalExpr(e.b, env); return mod(x + y); }
    // | .mul a b => do let x ← a.eval; let y ← b.eval; pure (x * y)
    case 'mul': { const x = evalExpr(e.a, env); const y = evalExpr(e.b, env); return mod(x * y); }
    // | .neg a => do let x ← a.eval; pure (-x)
    case 'neg': return mod(-evalExpr(e.a, env));
    // | .lt bits a b => do let x ← a.eval; let y ← b.eval;
    //     if fitsBits x bits && fitsBits y bits then pure (Fr.ofBool (x.val < y.val)) else none
    case 'lt': {
      const x = evalExpr(e.a, env);
      const y = evalExpr(e.b, env);
      if (fitsBits(x, e.bits) && fitsBits(y, e.bits)) return x < y ? 1n : 0n;
      return fail(`comparison at ${e.bits} bits of ${x} and ${y}: ${Number(e.bits) < FR_BITS ? 'an operand does not fit' : 'the width is not below 255'}`);
    }
    // | .eq a b => do let x ← a.eval; let y ← b.eval; pure (Fr.ofBool (x = y))
    case 'eq': { const x = evalExpr(e.a, env); const y = evalExpr(e.b, env); return x === y ? 1n : 0n; }
    // | .select c a b => do let c ← c.eval; let x ← a.eval; let y ← b.eval;
    //     let c ← asBool c; pure (if c then x else y)        (both branches evaluated)
    case 'select': {
      const c = evalExpr(e.c, env);
      const x = evalExpr(e.a, env);
      const y = evalExpr(e.b, env);
      return asBool(c, 'select condition') ? x : y;
    }
    // | .hash xs => do let xs ← Expr.evalList xs; pure (p.transientHash xs)
    // | .divmod quot bits a => x ← a.eval; if bits ≤ 248 then x / 2^bits or x % 2^bits else none
    case 'divmod': {
      const x = evalExpr(e.a, env);
      if (e.bits > 248) fail(`division by 2^${e.bits}: the width may not exceed 248`);
      const n = BigInt(e.bits);
      return e.quot ? x >> n : x & ((1n << n) - 1n);
    }
    case 'hash': return transientHash(evalList(e.xs, env));
    // | .phash high align xs => do let xs ← Expr.evalList xs; let digest ← p.persistentHash align xs;
    //     match bytesToNatives digest with | [lo, hi] => pure (if high then hi else lo) | _ => none
    case 'phash': {
      const xs = evalList(e.xs, env);
      const digest = persistentHash(e.align, xs);
      if (digest === null) return fail(`persistent hash: [${xs}] do not fit the alignment`);
      const natives = bytesToNatives(digest);
      if (natives.length !== 2) return fail('persistent hash: digest is not two elements');
      return e.high ? natives[1] : natives[0];
    }
    // | .zop op args => do let vs ← Expr.evalValList args; op.eval vs      (then `asNative`)
    case 'zop': {
      const x = evalVal(e, env);
      return typeof x === 'bigint' ? x : fail(`${e.op.kind} gives ${showVal(x)}, not a native field element`);
    }
    default: throw new Error(`unknown expression ${e.kind}`);
  }
}

/** `Expr.evalList`: left to right, the first failure fails. */
const evalList = (xs, env) => xs.map((x) => evalExpr(x, env));

/**
 * `Expr.evalVal`: a typed value. Only a variable and a `zop` can have a
 * non-native value; every other expression is native (`evalExpr`), and fails
 * on a typed operand exactly where `evalVal` does.
 */
function evalVal(e, env) {
  switch (e.kind) {
    case 'var': return env.get(e.var) ?? 0n;
    case 'zop': {
      const vs = e.args.map((a) => evalVal(a, env));
      const v = evalZop(e.op, vs);
      return v === null ? fail(`${e.op.kind} of [${vs.map(showVal).join(', ')}] is undefined`) : v;
    }
    default: return evalExpr(e, env);
  }
}

// ---------------------------------------------------------------- Range.holds

const showRange = (r) =>
  r.kind === 'bits' ? `bits ${r.n}` : r.kind === 'below' ? `below ${r.bound} (width ${r.width})` : r.kind;

function rangeHolds(r, x) {
  switch (r.kind) {
    // | .zero => x = 0
    case 'zero': return x === 0n;
    // | .bool => x = 0 || x = 1
    case 'bool': return x === 0n || x === 1n;
    // | .bits n => fitsBits x n
    case 'bits': return fitsBits(x, r.n);
    // | .below bound width => fitsBits x width && fitsBits (Fr.ofInt bound) width
    //                         && x.val < (Fr.ofInt bound).val
    case 'below': {
      if (r.width === undefined) throw new Error('range `below` without its width (contract.json older than damp-contract/5?)');
      const bound = frOfInt(r.bound);
      return fitsBits(x, r.width) && fitsBits(bound, r.width) && x < bound;
    }
    default: throw new Error(`unknown range ${r.kind}`);
  }
}

// ---------------------------------------------------------------- Exec.assign, bindInputs

/**
 * `Exec.assign`: bind each variable to its value, checking its range first.
 * `outs` is a list of `{ var, range }` (range null for none). The counts must match.
 */
function assign(env, outs, vals, what) {
  let k = 0;
  // | (v, range) :: rest, x :: xs => if r.holds x then assign (env.set v x) rest xs else none
  for (; k < outs.length && k < vals.length; k++) {
    const { var: v, range } = outs[k];
    if (range && !rangeHolds(range, vals[k])) fail(`${what}: value ${k} is ${vals[k]}, not in range ${showRange(range)}`);
    env.set(v, vals[k]);
  }
  // | [], [] => some env | _, _ => none
  if (outs.length !== vals.length) fail(`${what}: ${vals.length} value(s) for ${outs.length} variable(s)`);
}

/** `bindInputs (fun _ => 0)`: the counts must match. */
function bindInputs(vars, inputs) {
  if (vars.length !== inputs.length) fail(`${inputs.length} input(s) for ${vars.length} input variable(s)`);
  const env = new Map();
  vars.forEach((v, k) => env.set(v, inputs[k]));
  return env;
}

/** A circuit input of contract.json: a bare variable (native) or `{ var, type }`. */
const inputOf = (i) => (typeof i === 'number' ? { var: i, type: 'Scalar<BLS12-381>' } : i);

/**
 * `bindInputs` with typed inputs: a native input takes one element, a typed
 * one decodes its `encodedWidth` elements. All of them must be used.
 */
function bindInputsTyped(inputs, xs) {
  if (inputs.every((i) => typeof i === 'number')) return bindInputs(inputs, xs);
  const env = new Map();
  let k = 0;
  for (const i of inputs.map(inputOf)) {
    const t = tyOf(i.type);
    if (t.k === 'native') {
      if (k >= xs.length) fail(`${xs.length} input element(s): too few for the inputs`);
      env.set(i.var, xs[k++]);
      continue;
    }
    if (!typeValid(t)) fail(`input ${i.var} has type ${i.type}, which has no values`);
    const w = encodedWidth(t);
    if (xs.length - k < w) fail(`${xs.length} input element(s): too few for the inputs`);
    const v = decodeVal(t, xs.slice(k, k + w));
    if (v === null) fail(`input ${i.var}: [${xs.slice(k, k + w)}] is not a ${i.type}`);
    env.set(i.var, v);
    k += w;
  }
  if (k !== xs.length) fail(`${xs.length} input element(s) for ${k}`);
  return env;
}

/** A circuit output of contract.json: an expression (native) or `{ expr, type }`. */
const outputOf = (o) => (Object.hasOwn(o, 'expr') ? o : { expr: o, type: 'Scalar<BLS12-381>' });

/** `evalOutputs`: a native output is one element; a typed one must match its type and is encoded. */
function evalOutputs(outputs, env) {
  return outputs.map(outputOf).flatMap(({ expr, type }) => {
    const t = tyOf(type);
    if (t.k === 'native') return [evalExpr(expr, env)];
    const v = evalVal(expr, env);
    if (!typeMatches(t, v)) fail(`output ${showVal(v)} is not a ${type}`);
    const fs = encodeVal(v);
    return fs === null ? fail(`output ${showVal(v)} has no encoding`) : fs;
  });
}

/** `encodeArgList`: each argument's value, encoded. */
const encodeArgList = (args, env) =>
  args.flatMap((a) => {
    const v = evalVal(a, env);
    const fs = encodeVal(v);
    return fs === null ? fail(`witness argument ${showVal(v)} has no encoding`) : fs;
  });

/** A range check on a typed value: only a native value can pass one. */
function typedRangeHolds(range, v) {
  return typeof v === 'bigint' && rangeHolds(range, v);
}

/**
 * `Exec.assignTyped`: bind typed witness results from field elements. `outs` is
 * a list of `{ var, type, range }`; every element must be used.
 */
function assignTyped(env, outs, vals, what) {
  let k = 0;
  for (const [j, { var: v, type, range }] of outs.entries()) {
    const t = tyOf(type);
    if (t.k === 'native') {
      // | (v, .wire .native, range) :: rest, x :: tail => range check, then assign the rest
      if (k >= vals.length) fail(`${what}: ${vals.length} value(s), too few for the results`);
      const x = vals[k++];
      if (range && !rangeHolds(range, x)) fail(`${what}: value ${j} is ${x}, not in range ${showRange(range)}`);
      env.set(v, x);
      continue;
    }
    // | (v, ty, range) :: rest, xs => decode `encodedWidth ty` elements, range check, then the rest
    const w = encodedWidth(t);
    if (vals.length - k < w) fail(`${what}: ${vals.length} value(s), too few for the results`);
    const val = decodeVal(t, vals.slice(k, k + w));
    if (val === null) fail(`${what}: [${vals.slice(k, k + w)}] is not a ${type}`);
    if (range && !typedRangeHolds(range, val)) fail(`${what}: value ${j} is ${showVal(val)}, not in range ${showRange(range)}`);
    env.set(v, val);
    k += w;
  }
  if (k !== vals.length) fail(`${what}: ${vals.length} value(s) for ${k}`);
}

/** `readVal p t false`: the value of a statement not run, or a failure for a type with no values. */
function inactiveVal(type, what) {
  const t = tyOf(type);
  if (!typeValid(t)) fail(`${what}: ${type} has no values`);
  return defaultVal(t);
}

/** `readAllTyped p false`: every result its default, range-checked. */
function zeroTyped(env, outs, what) {
  outs.forEach(({ var: v, type, range }, j) => {
    const val = inactiveVal(type, what);
    if (range && !typedRangeHolds(range, val)) fail(`${what}: value ${j} is ${showVal(val)}, not in range ${showRange(range)}`);
    env.set(v, val);
  });
}

/** Bind a read and its `popeq` variables (`enc`) to the value and its encoding. */
function bindRead(env, { var: v, enc }, val, fs, what) {
  env.set(v, val);
  if (enc.length !== fs.length) fail(`${what}: ${fs.length} encoded element(s) for ${enc.length} variable(s)`);
  enc.forEach((w, i) => env.set(w, fs[i]));
}

const sameVars = (enc, v) => enc.length === 1 && enc[0] === v;

/**
 * `Exec.assignLedgerTyped`: bind typed ledger reads from the elements the
 * `popeq`s read. A typed value must decode and encode back to exactly its
 * elements.
 */
function assignLedgerTyped(env, reads, vals, what) {
  let k = 0;
  for (const r of reads) {
    const t = tyOf(r.type);
    if (t.k === 'native') {
      if (k >= vals.length) fail(`${what}: ${vals.length} value(s), too few for the reads`);
      const x = vals[k++];
      if (sameVars(r.enc, r.var)) env.set(r.var, x);
      else if (r.enc.length === 1) bindRead(env, r, x, [x], what);
      else fail(`${what}: a native read with ${r.enc.length} popeq variable(s)`);
      continue;
    }
    const w = encodedWidth(t);
    if (vals.length - k < w) fail(`${what}: ${vals.length} value(s), too few for the reads`);
    const slice = vals.slice(k, k + w);
    const val = decodeVal(t, slice);
    if (val === null) fail(`${what}: [${slice}] is not a ${r.type}`);
    const fs = encodeVal(val);
    if (fs === null || fs.length !== slice.length || fs.some((x, i) => x !== slice[i])) {
      fail(`${what}: [${slice}] is not the encoding of the ${r.type} it decodes to`);
    }
    if (r.enc.length !== fs.length) fail(`${what}: ${fs.length} encoded element(s) for ${r.enc.length} variable(s)`);
    bindRead(env, r, val, fs, what);
    k += w;
  }
  if (k !== vals.length) fail(`${what}: ${vals.length} value(s) for ${k}`);
}

/** `readLedgerTyped p false`: every read its default, its `popeq` variables its encoding. */
function zeroLedgerTyped(env, reads, what) {
  for (const r of reads) {
    const val = inactiveVal(r.type, what);
    if (isNativeType(r.type) && sameVars(r.enc, r.var)) { env.set(r.var, val); continue; }
    const fs = encodeVal(val);
    if (fs === null) fail(`${what}: the default ${r.type} has no encoding`);
    bindRead(env, r, val, fs, what);
  }
}

// ---------------------------------------------------------------- ledger instructions (Damp/IR/Impact.lean)

/** `Aligned.mapM`, `StateLit.mapM`, `Op.mapM`: apply `f` to every operand, in order. */
const mapAligned = (v, f) => ({ align: v.align, vals: v.vals.map(f) });
function mapStateLit(v, f) {
  switch (v.kind) {
    case 'cell': return { ...v, value: mapAligned(v.value, f) };
    case 'array': return { ...v, elems: v.elems.map((e) => mapStateLit(e, f)) };
    default: return v;   // null, map, merkleTree: no operands
  }
}
function mapOp(op, f) {
  switch (op.kind) {
    case 'popeq': return { ...op, result: op.result.map(f) };
    case 'addi':
    case 'subi': return { ...op, immediate: f(op.immediate) };
    case 'push': return { ...op, value: mapAligned(op.value, f) };
    case 'idx': return { ...op, path: op.path.map((k) => mapAligned(k, f)) };
    case 'idxStack': return { ...op, path: op.path.map((k) => mapAligned(k, f)) };
    case 'pushState': return { ...op, value: mapStateLit(op.value, f) };
    default: return op;
  }
}

/** `Impact.atomCode`. */
const atomCode = (a) => (a.kind === 'bytes' ? a.length : a.kind === 'compress' ? -1 : -2);

/**
 * `Op.encode`: the field elements an instruction contributes to the public
 * inputs. Constants are `Fr.ofInt`; each operand goes through `f`, in the
 * order the encoding lists them.
 */
function encodeOp(op, f) {
  const c = frOfInt;
  const aligned = (v) => [c(v.align.length), ...v.align.map((a) => c(atomCode(a))), ...v.vals.map(f)];
  const stateLit = (v) => {
    switch (v.kind) {
      case 'null': return [c(0)];
      case 'cell': return [c(1), ...aligned(v.value)];
      case 'map': return [c(0x02)];
      case 'array': return [c(16 * v.elems.length + 3), ...v.elems.flatMap(stateLit)];
      case 'merkleTree': return [c(16 * v.depth + 4)];
      default: throw new Error(`unknown state value ${v.kind}`);
    }
  };
  const store = (s) => c(s ? 0x11 : 0x10);
  switch (op.kind) {
    case 'lt': return [c(0x01)];
    case 'eq': return [c(0x02)];
    case 'type': return [c(0x03)];
    case 'size': return [c(0x04)];
    case 'and': return [c(0x06)];
    case 'or': return [c(0x07)];
    case 'neg': return [c(0x08)];
    case 'log': return [c(0x09)];
    case 'root': return [c(0x0a)];
    case 'pop': return [c(0x0b)];
    case 'popeq': return [c(op.cached ? 0x0d : 0x0c), c(op.align.length), ...op.align.map((a) => c(atomCode(a))), ...op.result.map(f)];
    case 'addi': return [c(0x0e), f(op.immediate)];
    case 'subi': return [c(0x0f), f(op.immediate)];
    case 'push': return [store(op.storage), c(1), ...aligned(op.value)];
    case 'pushNull': return [store(op.storage), c(0)];
    case 'add': return [c(0x14)];
    case 'sub': return [c(0x15)];
    case 'member': return [c(0x18)];
    case 'rem': return [c(op.cached ? 0x1a : 0x19)];
    case 'dup': return [c(0x30 + op.n)];
    case 'swap': return [c(0x40 + op.n)];
    case 'idx': {
      const base = op.cached ? (op.pushPath ? 0x80 : 0x60) : (op.pushPath ? 0x70 : 0x50);
      return [c(base + Math.max(0, op.path.length - 1)), ...op.path.flatMap(aligned)];
    }
    case 'ins': return [c((op.cached ? 0xa0 : 0x90) + op.n)];
    case 'ckpt': return [c(0xff)];
    case 'pushState': return [store(op.storage), ...stateLit(op.value)];
    case 'branch': return [c(0x12), c(op.skip)];
    case 'jmp': return [c(0x13), c(op.skip)];
    case 'concat': return [c(0x16), c(op.n)];
    case 'idxStack': return [c(0x60 + op.path.length), ...op.path.flatMap(aligned), c(-1)];
    case 'concatCached': return [c(0x17), c(op.n)];
    default: throw new Error(`unknown ledger op ${op.kind}`);
  }
}

/** `Exec.blank`: an instruction as sent to the ledger, its `popeq` result not yet known. */
const blank = (op) => (op.kind === 'popeq' ? { ...op, result: [] } : op);

/** `Exec.request`: every operand of every instruction evaluated, in order, then blanked. */
const request = (ops, env) => ops.map((op) => blank(mapOp(op, (x) => evalExpr(x, env))));

/**
 * `ledgerGroups`: one group of public inputs per instruction. Every operand is
 * evaluated whether or not the statement is active; the values are zeroed if not.
 */
const ledgerGroups = (env, active, ops) =>
  ops.map((op) => {
    const vals = encodeOp(op, (x) => evalExpr(x, env));
    return { active, vals: active ? vals : vals.map(() => 0n) };
  });

// ---------------------------------------------------------------- Exec.step

/**
 * `Exec.step`. `st` is the part of `Exec.State` the interpreter keeps itself
 * (env, priv, pub, groups); the private state and the ledger state live in the
 * runtime context and change only through the oracles `io.witness` and
 * `io.ledger`. Each oracle returns the answer and a `commit` that installs the
 * new private / ledger state once the statement has succeeded (in Lean the
 * new state is part of the step's result).
 */
async function step(io, st, s, ev) {
  switch (s.kind) {
    // | .bind v _ e => do let x ← e.eval; pure { s with env := s.env.set v x }
    case 'bind':
      st.env.set(s.var, evalExpr(s.expr, st.env));
      return;

    // | .assert cond _ => do let c ← cond.eval; let c ← asBool c; if c then pure s else none
    case 'assert': {
      const c = evalExpr(s.cond, st.env);
      if (!asBool(c, `condition of assert "${s.msg}"`)) fail(`failed assert: ${s.msg}`);
      return;
    }

    // | .constrain e r => do let x ← e.eval; if r.holds x then pure s else none
    case 'constrain': {
      const x = evalExpr(s.expr, st.env);
      if (!rangeHolds(s.range, x)) fail(`value ${x} out of range ${showRange(s.range)}`);
      return;
    }

    // | .witness guard name args outs _ => do
    case 'witness': {
      //   let g ← guard.eval p s.env
      const g = evalExpr(s.guard, st.env);
      //   if outs.isEmpty then
      //     if g = 1 then (ask the witness; it must return nothing; keep the new private state)
      //     else pure s
      if (s.outs.length === 0) {
        if (g === 1n) {
          const argVals = evalList(s.args, st.env);
          const { vals, commit } = await io.witness(s, argVals, ev);
          if (vals.length !== 0) fail(`witness ${s.name} returned a value where none is declared`);
          commit();
        }
        return;
      }
      //   let active ← asBool g
      if (asBool(g, `guard of witness ${s.name}`)) {
        //   let argVals ← Expr.evalList p s.env args
        const argVals = evalList(s.args, st.env);
        //   let (vals, private_) ← O.witness name argVals s.private_
        const { vals, commit } = await io.witness(s, argVals, ev);
        //   let env ← assign s.env outs vals
        assign(st.env, s.outs, vals, `result of witness ${s.name}`);
        //   pure { s with env, private_, priv := s.priv ++ vals }
        st.priv.push(...vals);
        commit();
      } else {
        //   let env ← assign s.env outs (outs.map fun _ => 0); pure { s with env }
        assign(st.env, s.outs, s.outs.map(() => 0n), `zero result of witness ${s.name}, not asked`);
      }
      return;
    }

    // | .ledger guard reads ops => do
    case 'ledger': {
      //   let g ← guard.eval p s.env
      const g = evalExpr(s.guard, st.env);
      //   if reads.isEmpty && ops.isEmpty then pure s
      if (s.reads.length === 0 && s.ops.length === 0) return;
      const reads = s.reads.map((v) => ({ var: v, range: null }));
      //   let active ← asBool g
      if (asBool(g, 'guard of ledger statement')) {
        //   let req ← request p s.env ops
        const req = request(s.ops, st.env);
        //   let (vals, ledger) ← O.ledger req s.ledger
        const { vals, commit } = io.ledger(req, ev);
        //   let env ← assign s.env (reads.map fun v => (v, none)) vals
        assign(st.env, reads, vals, 'ledger reads');
        //   let groups ← ledgerGroups p env true ops
        const groups = ledgerGroups(st.env, true, s.ops);
        //   pure { s with env, ledger, pub := s.pub ++ vals, groups := s.groups ++ groups }
        st.pub.push(...vals);
        st.groups.push(...groups);
        commit();
      } else {
        //   let env ← assign s.env (reads.map fun v => (v, none)) (reads.map fun _ => 0)
        assign(st.env, reads, reads.map(() => 0n), 'zero reads of ledger statement, not run');
        //   let groups ← ledgerGroups p env false ops; pure { s with env, groups := s.groups ++ groups }
        st.groups.push(...ledgerGroups(st.env, false, s.ops));
      }
      return;
    }

    // | .bindVal v _ e => do let x ← e.evalVal p s.env; pure { s with env := s.env.setVal v x }
    case 'bindVal':
      st.env.set(s.var, evalVal(s.expr, st.env));
      return;

    // | .constrainEq a b => do let va ← a.evalVal; let vb ← b.evalVal; if va = vb then pure s else none
    case 'constrainEq': {
      const a = evalVal(s.a, st.env);
      const b = evalVal(s.b, st.env);
      if (!valEq(a, b)) fail(`constrain_eq: ${showVal(a)} is not ${showVal(b)}`);
      return;
    }

    // | .unpack op inp outs => do let v ← inp.evalVal; let vs ← op.eval v;
    //     if outs.length = vs.length then (bind each) else none
    case 'unpack': {
      const v = evalVal(s.input, st.env);
      const vs = evalUnpack(s.op, v);
      if (vs === null) fail(`${s.op} of ${showVal(v)} is undefined`);
      if (vs.length !== s.outs.length) fail(`${s.op} of ${showVal(v)} gives ${vs.length} value(s) for ${s.outs.length} variable(s)`);
      s.outs.forEach((w, i) => st.env.set(w, vs[i]));
      return;
    }

    // | .witnessTyped guard name args outs _ => do
    case 'witnessTyped': {
      //   let g ← guard.eval p s.env
      const g = evalExpr(s.guard, st.env);
      //   if outs.isEmpty then
      //     if g = 1 then (ask the witness on `encodeArgList args`; it must return nothing) else pure s
      if (s.outs.length === 0) {
        if (g === 1n) {
          const argVals = encodeArgList(s.args, st.env);
          const { vals, commit } = await io.witness(s, argVals, ev);
          if (vals.length !== 0) fail(`witness ${s.name} returned a value where none is declared`);
          commit();
        }
        return;
      }
      //   let active ← asBool g
      if (asBool(g, `guard of witness ${s.name}`)) {
        //   let argVals ← encodeArgList p s.env args
        const argVals = encodeArgList(s.args, st.env);
        //   let (vals, private_, ledger) ← O.witness name argVals s.private_ s.ledger
        const { vals, commit } = await io.witness(s, argVals, ev);
        //   let env ← assignTyped p s.env outs vals
        assignTyped(st.env, s.outs, vals, `result of witness ${s.name}`);
        //   pure { s with env, private_, ledger, priv := s.priv ++ vals }
        st.priv.push(...vals);
        commit();
      } else {
        //   let (env, _) ← readAllTyped p false s.env outs []; pure { s with env }
        zeroTyped(st.env, s.outs, `default result of witness ${s.name}, not asked`);
      }
      return;
    }

    // | .ledgerTyped guard reads ops => do
    case 'ledgerTyped': {
      //   let g ← guard.eval p s.env
      const g = evalExpr(s.guard, st.env);
      //   if reads.isEmpty && ops.isEmpty then pure s
      if (s.reads.length === 0 && s.ops.length === 0) return;
      //   let active ← asBool g
      if (asBool(g, 'guard of ledger statement')) {
        //   let req ← request p s.env ops
        const req = request(s.ops, st.env);
        //   let (vals, ledger) ← O.ledger req s.ledger
        const { vals, commit } = io.ledger(req, ev);
        //   let env ← assignLedgerTyped p s.env reads vals
        assignLedgerTyped(st.env, s.reads, vals, 'ledger reads');
        //   let groups ← ledgerGroups p env true ops
        const groups = ledgerGroups(st.env, true, s.ops);
        //   pure { s with env, ledger, pub := s.pub ++ vals, groups := s.groups ++ groups }
        st.pub.push(...vals);
        st.groups.push(...groups);
        commit();
      } else {
        //   let (env, _) ← readLedgerTyped p false s.env reads []
        zeroLedgerTyped(st.env, s.reads, 'default reads of ledger statement, not run');
        //   let groups ← ledgerGroups p env false ops; pure { s with env, groups := s.groups ++ groups }
        st.groups.push(...ledgerGroups(st.env, false, s.ops));
      }
      return;
    }

    default: throw new Error(`unknown statement ${s.kind}`);
  }
}

// ---------------------------------------------------------------- the oracles, through the runtime

/** A runtime instruction from one whose operands are field elements (as `request` makes them). */
function runtimeOp(op) {
  const aligned = (v) => alignedOfFields(v.align, v.vals);
  if (SIMPLE_OPS.has(op.kind)) return op.kind;
  switch (op.kind) {
    case 'dup': return { dup: { n: op.n } };
    case 'swap': return { swap: { n: op.n } };
    case 'idx':
      return { idx: { cached: op.cached, pushPath: op.pushPath, path: op.path.map((k) => ({ tag: 'value', value: aligned(k) })) } };
    case 'popeq': return { popeq: { cached: op.cached, result: undefined } };
    case 'push': return { push: { storage: op.storage, value: rt.StateValue.newCell(aligned(op.value)).encode() } };
    case 'pushNull': return { push: { storage: op.storage, value: rt.StateValue.newNull().encode() } };
    case 'pushState': return { push: { storage: op.storage, value: stateValueOf(op.value, aligned).encode() } };
    case 'branch': return { branch: { skip: op.skip } };
    case 'jmp': return { jmp: { skip: op.skip } };
    case 'concat': return { concat: { cached: false, n: op.n } };
    case 'idxStack':
      return { idx: { cached: true, pushPath: false, path: [...op.path.map((k) => ({ tag: 'value', value: aligned(k) })), { tag: 'stack' }] } };
    case 'concatCached': return { concat: { cached: true, n: op.n } };
    case 'ins': return { ins: { cached: op.cached, n: op.n } };
    case 'rem': return { rem: { cached: op.cached } };
    case 'addi': return { addi: { immediate: Number(op.immediate) } };
    case 'subi': return { subi: { immediate: Number(op.immediate) } };
    default: throw new Error(`unknown ledger op ${op.kind}`);
  }
}

const SIMPLE_OPS = new Set(['lt', 'eq', 'type', 'size', 'and', 'or', 'neg', 'log', 'root', 'pop', 'add', 'sub', 'member', 'ckpt']);

/** A runtime StateValue from a literal state value. */
function stateValueOf(v, aligned) {
  switch (v.kind) {
    case 'null': return rt.StateValue.newNull();
    case 'cell': return rt.StateValue.newCell(aligned(v.value));
    case 'map': return rt.StateValue.newMap(new rt.StateMap());
    case 'array': return v.elems.reduce((arr, e) => arr.arrayPush(stateValueOf(e, aligned)), rt.StateValue.newArray());
    case 'merkleTree': return rt.StateValue.newBoundedMerkleTree(new rt.StateBoundedMerkleTree(v.depth));
    default: throw new Error(`unknown state value ${v.kind}`);
  }
}

/** Field elements read by the `popeq`s of the instructions just appended to the transcript. */
function readsOf(ops, recorded) {
  const out = [];
  ops.forEach((op, i) => {
    if (op.kind === 'popeq') out.push(...fieldsOfAligned(op.align, recorded[i].popeq.result.value));
  });
  return out;
}

const isFieldElement = (x) => typeof x === 'bigint' && x >= 0n && x < MODULUS;
const errorText = (e) => (e instanceof Error ? e.message : String(e));

/**
 * The two oracles of `Exec.Oracles`, implemented with the user's witnesses and
 * the runtime's ledger VM. An oracle that refuses (`none`) throws a Failure.
 */
function oracles(spec, witnesses, context, ppd) {
  const cc = context.callContext;
  return {
    // O.witness name argVals private_ : the field elements of the witness's
    // result. The JS value is converted at the boundary: it must be a value of
    // the witness's declared shape (the runtime's descriptors check it), else
    // the oracle refuses.
    witness(s, argVals, ev) {
      ev.witness = { name: s.name, args: argVals, answer: null };
      if (Object.hasOwn(BUILTIN_WITNESSES, s.name)) return builtinWitness(s, argVals, ev, context, ppd);
      if (isCallWitness(s.name)) return callWitness(spec, s, argVals, ev, context, ppd);
      const impl = witnesses[s.name];
      if (typeof impl !== 'function') fail(`no implementation for witness ${s.name}`);
      let next, aligned, vals;
      try {
        const wctx = rt.createWitnessContext(
          ledgerView(spec, cc.currentQueryContext.state), cc.currentPrivateState, cc.currentQueryContext.address);
        const out = impl(wctx, ...argVals);
        if (!Array.isArray(out) || out.length !== 2) throw new Error('a witness must return [nextPrivateState, value]');
        [next] = out;
        checkShape(s.shape, out[1], 'return value');
        const leaves = flatten(s.shape, out[1]);
        aligned = alignedOfLeaves(leaves);
        vals = fieldsOfLeaves(leaves);
        if (!vals.every(isFieldElement)) throw new Error('result is not made of field elements');
      } catch (e) {
        ev.witness.error = errorText(e);
        return fail(`witness ${s.name} refused: ${errorText(e)}`);
      }
      ev.witness.answer = vals;
      return {
        vals,
        commit: () => {
          cc.currentPrivateState = next;
          ppd.privateTranscriptOutputs.push(aligned);
        },
      };
    },
    // O.ledger req ledger : run the instructions; the field elements their
    // `popeq`s read, in order. The runtime updates its state as it runs them;
    // the call works on a copy of the caller's context, so a failure later in
    // the statement leaves the caller's state as it was.
    ledger(req, ev) {
      ev.ledger = { request: req.flatMap((op) => encodeOp(op, (x) => x)), answer: null };
      let vals;
      try {
        const ops = req.map(runtimeOp);
        const from = ppd.publicTranscript.length;
        rt.queryLedgerState(context, ppd, ops);
        vals = readsOf(req, ppd.publicTranscript.slice(from));
      } catch (e) {
        ev.ledger.error = errorText(e);
        return fail(`ledger refused: ${errorText(e)}`);
      }
      ev.ledger.answer = vals;
      return { vals, commit: () => {} };
    },
  };
}

// ---------------------------------------------------------------- built-in witnesses
//
// Compact's `ownPublicKey`, `createZswapInput` and `createZswapOutput` are
// witnesses whose implementation is the runtime's, not the user's: they read
// and extend the call's Zswap local state (`context.callContext.
// currentZswapLocalState`), exactly as compactc's generated module calls them.
// To the definition (`Exec.step`) they are witnesses like any other. Their
// argument shapes are fixed by the standard library (Damp/Lang/Tokens.lean), so the
// field elements of their arguments are turned back into the JS values the
// runtime expects here.

const BYTES32 = { kind: 'bytes', length: 32 };
const U128 = { kind: 'uint', max: ((1n << 128n) - 1n).toString() };
const bytesStruct = (name) => ({ kind: 'struct', name, fieldNames: ['bytes'], fields: [BYTES32] });
const COIN_FIELDS = ['nonce', 'color', 'value'];
const COIN = { kind: 'struct', name: 'ShieldedCoinInfo', fieldNames: COIN_FIELDS, fields: [BYTES32, BYTES32, U128] };
const QUALIFIED_COIN = {
  kind: 'struct', name: 'QualifiedShieldedCoinInfo', fieldNames: [...COIN_FIELDS, 'mt_index'],
  fields: [BYTES32, BYTES32, U128, { kind: 'uint', max: ((1n << 64n) - 1n).toString() }],
};
const RECIPIENT = {
  kind: 'struct', name: 'Either', fieldNames: ['is_left', 'left', 'right'],
  fields: [{ kind: 'bool' }, bytesStruct('ZswapCoinPublicKey'), bytesStruct('ContractAddress')],
};

/** Each built-in: the shapes of its arguments, and what it does given them as JS values. */
const BUILTIN_WITNESSES = {
  ownPublicKey: { args: [], run: (context) => rt.ownPublicKey(context) },
  createZswapInput: { args: [QUALIFIED_COIN], run: (context, coin) => rt.createZswapInput(context, coin) },
  createZswapOutput: {
    args: [COIN, RECIPIENT],
    run: (context, coin, recipient) => rt.createZswapOutput(context, coin, recipient),
  },
};

/** The names a contract's own witnesses may not use. */
export const RESERVED_WITNESSES = Object.freeze(Object.keys(BUILTIN_WITNESSES));

/**
 * `O.witness` for a built-in: decode the arguments, run the runtime function on
 * the call's context when the statement commits (it updates the Zswap local
 * state), and answer with the field elements of its result.
 */
function builtinWitness(s, argVals, ev, context, ppd) {
  const b = BUILTIN_WITNESSES[s.name];
  let args, vals, aligned, result;
  try {
    let k = 0;
    const next = () => {
      if (k >= argVals.length) throw new Error('too few arguments');
      return argVals[k++];
    };
    args = b.args.map((shape) => build(shape, (ty) => fromFields(ty, next)));
    if (k !== argVals.length) throw new Error(`${argVals.length} argument field element(s) for ${k}`);
    // The arguments must convert back to exactly the field elements given.
    const back = fieldsOfLeaves(b.args.flatMap((shape, i) => flatten(shape, args[i])));
    if (back.some((x, i) => x !== argVals[i])) throw new Error('arguments are not values of their types');
    // Only `ownPublicKey` has a result, and it changes nothing; the others are
    // run at commit, when they change the Zswap local state.
    result = s.name === 'ownPublicKey' ? b.run(context) : [];
    const leaves = flatten(s.shape, result);
    aligned = alignedOfLeaves(leaves);
    vals = fieldsOfLeaves(leaves);
  } catch (e) {
    ev.witness.error = errorText(e);
    return fail(`built-in witness ${s.name} refused: ${errorText(e)}`);
  }
  ev.witness.answer = vals;
  return {
    vals,
    commit: () => {
      if (s.name !== 'ownPublicKey') b.run(context, ...args);
      ppd.privateTranscriptOutputs.push(aligned);
    },
  };
}

// ---------------------------------------------------------------- cross-contract calls
//
// A call of circuit `c` of a contract of type `I` (an `interface` in Lean;
// Compact's `contract I { … }`) is, in the IR, a witness named `call:I.c`
// whose arguments are the callee's address (2 field elements) and the call's
// arguments, and whose answer is the callee's results followed by the random
// opening of the communication commitment (Damp/Lang/Calls.lean). To the definition
// it is a witness like any other. The executor answers it by running the
// callee through the runtime's `crossContractCall`, exactly what compactc's
// module does at the call site: the runtime resolves the callee's module
// (`context.moduleProvider`) and deployed state (`context.stateProvider`),
// checks the module against the declared contract type and its verifier key
// fingerprints against the deployed keys, runs the callee's circuit on its own
// query context (its proof data goes onto `context.callProofDataTrace`), and
// samples the opening. The runtime also makes the kernel claim of the call on
// the caller's query context; in Damp that claim is an instruction sequence of
// the caller's circuit (the ledger statement after the witness), so the
// runtime's own claim is undone here and the circuit's runs instead: the same
// instructions with the same operands, so the same transcript and state.

export const CALL_PREFIX = 'call:';
const isCallWitness = (name) => typeof name === 'string' && name.startsWith(CALL_PREFIX);

/** The contract type and declared circuit a call witness names, from `spec.interfaces`. */
function calleeOf(spec, name) {
  const rest = name.slice(CALL_PREFIX.length);
  const dot = rest.lastIndexOf('.');
  const iface = (spec.interfaces ?? []).find((i) => i.name === rest.slice(0, dot));
  return { iface, circuit: iface?.circuits.find((c) => c.name === rest.slice(dot + 1)) };
}

const isInterface = (spec, shape) =>
  shape.kind === 'struct' && shape.fieldNames.length === 1 && shape.fieldNames[0] === 'bytes' &&
  (spec.interfaces ?? []).some((i) => i.name === shape.name);

/**
 * A shape as a signature type (the runtime's `SignatureType`, compactc's
 * `circuitSignatures` / `declaredInterfaces`). A struct shape named after one
 * of the contract's contract types is that contract type. Damp's enum shape
 * carries neither the enum's name nor its variants' names, so an enum is
 * written with placeholders: it conforms to a Damp contract's, not to
 * compactc's.
 */
function signatureType(spec, shape) {
  switch (shape.kind) {
    case 'field': return { tag: 'Field' };
    case 'bool': return { tag: 'Boolean' };
    case 'uint': return { tag: 'Uint', maxval: String(shape.max) };
    case 'bytes': return { tag: 'Bytes', length: Number(shape.length) };
    case 'enum':
      return { tag: 'Enum', name: 'enum', elements: Array.from({ length: Number(shape.max) + 1 }, (_, i) => String(i)) };
    case 'zkir': return typedSignature(tyOf(shape.type));
    case 'struct':
      if (isInterface(spec, shape)) {
        return { tag: 'Contract', name: shape.name, circuits: declarationOf(spec, spec.interfaces.find((i) => i.name === shape.name)) };
      }
      return { tag: 'Struct', name: shape.name, elements: shape.fields.map((f, i) => ({ name: shape.fieldNames[i], type: signatureType(spec, f) })) };
    case 'tuple': return { tag: 'Tuple', types: shape.elems.map((e) => signatureType(spec, e)) };
    case 'vector': return { tag: 'Vector', length: Number(shape.length), type: signatureType(spec, shape.elem) };
    default: throw new Error(`unknown shape ${shape.kind}`);
  }
}

/**
 * The signature type of a typed leaf: the Compact type with the same JS form
 * (compactc's bare tags for the curve types). Bool, Byte and Bytes<N> are
 * written as Boolean, Uint<8> and Bytes<N>.
 */
function typedSignature(t) {
  switch (t.k) {
    case 'native': return { tag: 'Field' };
    case 'bool': return { tag: 'Boolean' };
    case 'byte': return { tag: 'Uint', maxval: '255' };
    case 'bytes': return { tag: 'Bytes', length: t.n };
    case 'point': return { tag: `${t.c}Point` };
    case 'ff': return { tag: t.w === 'Scalar<Jubjub>' ? 'JubjubScalar' : `${t.c}${t.base ? 'Base' : 'Scalar'}` };
    default: throw new Error(`unknown type ${t.k}`);
  }
}

/** A contract type as the runtime's `InterfaceDescriptor` (compactc's `declaredInterfaces[I]`). */
export function declarationOf(spec, iface) {
  return Object.fromEntries(iface.circuits.map((c) => [c.name, {
    argumentTypes: c.args.map((a) => signatureType(spec, a.shape)),
    resultType: signatureType(spec, c.result),
  }]));
}

/** compactc's `circuitSignatures` for a Damp contract: what a caller's runtime checks it against. */
export function circuitSignatures(spec) {
  return Object.fromEntries(spec.circuits.map((c) => [c.name, {
    pure: !c.proof && !c.body.some((s) => s.kind === 'witness' || s.kind === 'witnessTyped'),
    provable: !!c.proof,
    argumentTypes: c.args.map((a) => signatureType(spec, a.shape)),
    resultType: signatureType(spec, c.result),
  }]));
}

/** compactc's `declaredInterfaces` for a Damp contract. */
export const declaredInterfaces = (spec) =>
  Object.fromEntries((spec.interfaces ?? []).map((i) => [i.name, declarationOf(spec, i)]));

const alignedKey = (a) =>
  JSON.stringify(a, (_k, v) =>
    (v instanceof Uint8Array ? Array.from(v, (b) => b.toString(16).padStart(2, '0')).join('') : typeof v === 'bigint' ? `${v}` : v));

/**
 * `O.witness` for a cross-contract call: decode the address and arguments, run
 * the callee, and answer with the field elements of its result and of the
 * commitment's opening. The callee runs when the witness is asked: its answer
 * is its result. If the statement then fails, so does the whole call, whose
 * context is a copy, so nothing the callee did survives. At commit, the two
 * aligned values compactc's module records are pushed onto the private
 * transcript: the callee's output, then the opening.
 */
async function callWitness(spec, s, argVals, ev, context, ppd) {
  let vals, outputs;
  try {
    const { iface, circuit } = calleeOf(spec, s.name);
    if (!circuit) throw new Error(`not a circuit of a contract type declared in contract.json`);
    let k = 0;
    const next = () => {
      if (k >= argVals.length) throw new Error('too few arguments');
      return argVals[k++];
    };
    const address = fromFields(BYTES32, next);
    const args = circuit.args.map((a) => build(a.shape, (ty) => fromFields(ty, next)));
    if (k !== argVals.length) throw new Error(`${argVals.length} argument field element(s) for ${k}`);
    const back = [...toFields(BYTES32, address), ...fieldsOfLeaves(circuit.args.flatMap((a, i) => flatten(a.shape, args[i])))];
    if (back.some((x, i) => x !== argVals[i])) throw new Error('arguments are not values of their types');

    // The runtime's own claim of the call is undone: the circuit claims it.
    const cc = context.callContext;
    const self = cc.contractAddress;
    const saved = { qc: cc.currentQueryContext, gas: cc.currentGasCost, cell: context.queryContexts?.[self], cost: context.gasCosts?.[self] };
    const scratch = emptyProofData();
    const result = await rt.crossContractCall({
      context,
      interfaceName: iface.name,
      declaration: declarationOf(spec, iface),
      calleeCircuitId: circuit.name,
      calleeAddress: rt.decodeContractAddress(address),
      partialProofData: scratch,
      args,
    });
    cc.currentQueryContext = saved.qc;
    cc.currentGasCost = saved.gas;
    if (context.queryContexts) context.queryContexts[self] = saved.cell;
    if (context.gasCosts) context.gasCosts[self] = saved.cost;

    outputs = scratch.privateTranscriptOutputs;
    if (outputs.length !== 2) throw new Error(`the runtime recorded ${outputs.length} private outputs, expected 2`);
    const leaves = flatten(circuit.result, result);
    if (alignedKey(alignedOfLeaves(leaves)) !== alignedKey(outputs[0])) {
      throw new Error('the callee\'s output is not its result as the contract type declares it');
    }
    vals = [...fieldsOfLeaves(leaves), rt.valueToBigInt(outputs[1].value)];
    if (!vals.every(isFieldElement)) throw new Error('result is not made of field elements');
  } catch (e) {
    ev.witness.error = errorText(e);
    return fail(`cross-contract call ${s.name.slice(CALL_PREFIX.length)} refused: ${errorText(e)}`);
  }
  ev.witness.answer = vals;
  return { vals, commit: () => { ppd.privateTranscriptOutputs.push(...outputs); } };
}

// ---------------------------------------------------------------- ledger view
//
// The public state as JS values, for witnesses and for applications reading a
// contract's state. Cells and counters are values; maps and sets are small
// objects. Other kinds are exposed as their raw StateValue.

const decodeAligned = (shape, aligned) => {
  const atoms = [...aligned.value];
  return build(shape, (ty) => (ty.kind === 'zkir' ? typedOfAtoms(tyOf(ty.type), atoms) : descriptor(ty).fromValue(atoms)));
};

/**
 * @param spec   the contract's `contract.json`
 * @param state  a ChargedState or StateValue holding the contract's ledger
 */
export function ledgerView(spec, state) {
  const root = state instanceof rt.StateValue ? state : state.state;
  const slots = root.asArray();
  const view = {};
  for (const f of spec.ledger) {
    const slot = () => slots[f.index];
    switch (f.type.kind) {
      case 'cell':
        Object.defineProperty(view, f.name, { enumerable: true, get: () => decodeAligned(f.type.shape, slot().asCell()) });
        break;
      case 'counter':
        Object.defineProperty(view, f.name, { enumerable: true, get: () => decodeAligned(U64, slot().asCell()) });
        break;
      case 'map': {
        const key = (k) => alignedOfShape(f.type.key, k);
        view[f.name] = {
          member: (k) => slot().asMap().get(key(k)) !== undefined,
          lookup: (k) => {
            const v = slot().asMap().get(key(k));
            if (v === undefined) throw new rt.CompactError(`${f.name}: key not present`);
            return decodeAligned(f.type.value, v.asCell());
          },
          size: () => BigInt(slot().asMap().keys().length),
          isEmpty: () => slot().asMap().keys().length === 0,
          *[Symbol.iterator]() {
            const m = slot().asMap();
            for (const k of m.keys()) yield [decodeAligned(f.type.key, k), decodeAligned(f.type.value, m.get(k).asCell())];
          },
        };
        break;
      }
      case 'set': {
        const key = (k) => alignedOfShape(f.type.elem, k);
        view[f.name] = {
          member: (k) => slot().asMap().get(key(k)) !== undefined,
          size: () => BigInt(slot().asMap().keys().length),
          isEmpty: () => slot().asMap().keys().length === 0,
          *[Symbol.iterator]() {
            for (const k of slot().asMap().keys()) yield decodeAligned(f.type.elem, k);
          },
        };
        break;
      }
      default:
        Object.defineProperty(view, f.name, { enumerable: true, get: slot });
    }
  }
  return view;
}

// ---------------------------------------------------------------- circuits
//
// The trace. `makeContract(spec, witnesses, { trace })` calls `trace(record)`
// once per circuit call (and once for the constructor), when the call has
// completed or failed. Off unless given. A record is
//
//   { circuit,                  the circuit's name ('constructor' for the constructor)
//     inputs,                   the circuit inputs as field elements (bigint[]), or null
//                               when the arguments could not be converted at all
//     steps: [{ index, kind,    each statement, as it starts
//               witness?: { name, args, answer, error? },   a witness asked: its
//                               arguments and its answer (field elements), or
//                               answer null and the error if it refused
//               ledger?:  { request, answer, error? } }],   the ledger asked: the
//                               instructions sent (their public-input encoding,
//                               popeq results blank) and the field elements read
//     groups,                   the public inputs declared, [{ active, vals }]
//     outputs,                  the output field elements, or null
//     failure,                  null, or { at, reason }: `at` is a statement index,
//                               'inputs' or 'outputs' (where the definition fails), or
//                               'arguments' / 'result' (the boundary conversions)
//     proofData }               the proof data recorded (partial if the call failed)

/** A call failed: where, and why. */
const failedAt = (circuit, at, reason) =>
  new rt.CompactError(`${circuit.name}: ${typeof at === 'number' ? `statement ${at} (${circuit.body[at].kind})` : at}: ${reason}`);

function newRecord(name, ppd) {
  return { circuit: name, inputs: null, steps: [], groups: [], outputs: null, failure: null, proofData: ppd };
}

/**
 * `Exec.run`, with the boundary conversions around it: the JS arguments to
 * circuit inputs before, the output field elements to a JS value after.
 * Records into `ppd` and `rec`; returns the result as a JS value.
 */
async function execBody(spec, circuit, witnesses, context, ppd, args, rec) {
  // ---- boundary: arguments to field elements
  if (args.length !== circuit.args.length) {
    rec.failure = { at: 'arguments', reason: `expected ${circuit.args.length} argument(s), received ${args.length}` };
    throw failedAt(circuit, 'arguments', rec.failure.reason);
  }
  // Each argument a value of its declared type, checked as compactc's module checks it.
  try {
    circuit.args.forEach((a, k) => checkShape(a.shape, args[k], `argument ${k + 1}${a.name ? ` (${a.name})` : ''}`));
  } catch (e) {
    rec.failure = { at: 'arguments', reason: errorText(e) };
    throw failedAt(circuit, 'arguments', rec.failure.reason);
  }
  const leaves = circuit.args.flatMap((a, k) => flatten(a.shape, args[k]));
  try {
    ppd.input = alignedOfLeaves(leaves);   // the runtime's descriptors check every value against its type
  } catch (e) {
    // Not a value of the argument types: rejected before the circuit runs. The
    // trace still gets the field elements where they can be formed, so that a
    // test can confirm the circuit would reject them too.
    try { rec.inputs = fieldsOfLeaves(leaves).map((x) => (isFieldElement(x) ? x : null)); } catch { /* none */ }
    rec.failure = { at: 'arguments', reason: errorText(e) };
    throw failedAt(circuit, 'arguments', rec.failure.reason);
  }
  const inputs = fieldsOfLeaves(leaves);
  rec.inputs = inputs;

  const io = oracles(spec, witnesses, context, ppd);
  let at = 'inputs';
  let outs;
  try {
    // let env ← bindInputs (fun _ => 0) c.inputs inputs
    const st = { env: bindInputsTyped(circuit.inputs, inputs), priv: [], pub: [], groups: rec.groups };
    // let s ← steps p O c.body.toList { env, private_, ledger }     (Exec.steps: one step per statement, in order)
    for (const [i, s] of circuit.body.entries()) {
      at = i;
      const ev = { index: i, kind: s.kind };
      rec.steps.push(ev);
      await step(io, st, s, ev);
    }
    // let outputs ← Expr.evalList p s.env c.outputs
    at = 'outputs';
    outs = evalOutputs(circuit.outputs, st.env);
    rec.outputs = outs;
  } catch (e) {
    if (!(e instanceof Failure)) throw e;
    rec.failure = { at, reason: e.message };
    throw failedAt(circuit, at, e.message);
  }

  // ---- boundary: output field elements to a JS value. It must convert back to
  // exactly the same field elements, or the proof data would claim other outputs.
  let k = 0;
  let result, back;
  try {
    result = build(circuit.result, (ty) => fromFields(ty, () => outs[k++]));
    back = fieldsOfLeaves(flatten(circuit.result, result));
  } catch { back = null; }
  if (back === null || k !== outs.length || back.length !== outs.length || back.some((x, i) => x !== outs[i])) {
    rec.failure = { at: 'result', reason: `outputs [${outs}] are not a value of the result type` };
    throw failedAt(circuit, 'result', rec.failure.reason);
  }
  return result;
}

const emptyProofData = () => ({ input: { value: [], alignment: [] }, output: undefined, publicTranscript: [], privateTranscriptOutputs: [] });

async function runCircuit(spec, circuit, witnesses, contextIn, args, trace) {
  const context = rt.copyCircuitContext(contextIn);
  const ppd = emptyProofData();
  const rec = newRecord(circuit.name, ppd);
  try {
    const result = await execBody(spec, circuit, witnesses, context, ppd, args, rec);
    try {
      ppd.output = alignedOfShape(circuit.result, result);
    } catch (e) {
      rec.failure = { at: 'result', reason: errorText(e) };
      throw failedAt(circuit, 'result', rec.failure.reason);
    }
    rt.finalizeCallProofData(context, ppd);
    return { result, context, gasCost: context.callContext.currentGasCost, proofData: ppd };
  } catch (e) {
    rec.failure ??= { at: 'runtime', reason: errorText(e) };
    throw e;
  } finally {
    trace?.(rec);
  }
}

// ---------------------------------------------------------------- contract

const U8 = { kind: 'uint', max: '255' };
const U64 = { kind: 'uint', max: ((1n << 64n) - 1n).toString() };

/** The state a ledger field starts in. */
const initialStateValue = (field) => {
  switch (field.type.kind) {
    case 'cell': return rt.StateValue.newCell(alignedOfShape(field.type.shape, build(field.type.shape, zeroLeaf)));
    case 'counter': return rt.StateValue.newCell(alignedOfLeaves([{ ty: U64, val: 0n }]));
    case 'map':
    case 'mapOf':
    case 'set': return rt.StateValue.newMap(new rt.StateMap());
    case 'list':
      return rt.StateValue.newArray().arrayPush(rt.StateValue.newNull()).arrayPush(rt.StateValue.newNull())
        .arrayPush(rt.StateValue.newCell(alignedOfLeaves([{ ty: U64, val: 0n }])));
    case 'merkleTree':
    case 'historicMerkleTree': {
      const arr = rt.StateValue.newArray()
        .arrayPush(rt.StateValue.newBoundedMerkleTree(new rt.StateBoundedMerkleTree(field.type.depth)))
        .arrayPush(rt.StateValue.newCell(alignedOfLeaves([{ ty: U64, val: 0n }])));
      return field.type.kind === 'merkleTree' ? arr : arr.arrayPush(rt.StateValue.newMap(new rt.StateMap()));
    }
    default: throw new Error(`unknown ledger type ${field.type.kind}`);
  }
};

const slotKey = (i) => rt.StateValue.newCell(alignedOfLeaves([{ ty: U8, val: BigInt(i) }])).encode();

/** The instructions that install a field's initial state, as compactc's `initialState` issues them. */
const initialOps = (field) => {
  const key = { push: { storage: false, value: slotKey(field.index) } };
  const value = { push: { storage: true, value: initialStateValue(field).encode() } };
  if (field.type.kind !== 'historicMerkleTree') return [key, value, { ins: { cached: false, n: 1 } }];
  // A historic tree starts with its (empty) root among the past roots.
  return [key, value,
    { idx: { cached: false, pushPath: true, path: [{ tag: 'value', value: alignedOfLeaves([{ ty: U8, val: 2n }]) }] } },
    { dup: { n: 2 } },
    { idx: { cached: false, pushPath: false, path: [{ tag: 'value', value: alignedOfLeaves([{ ty: U8, val: 0n }]) }] } },
    'root',
    { push: { storage: true, value: rt.StateValue.newNull().encode() } },
    { ins: { cached: true, n: 2 } },
    { ins: { cached: false, n: 1 } }];
};

/**
 * Build a contract object from the exported `contract.json` and witness
 * implementations. Witnesses have the Compact shape:
 * `(witnessContext, ...args) => [nextPrivateState, value]`.
 *
 * `options.trace`, if given, is called with a record of every call (see
 * "The trace" above and docs/executor.md). Off by default.
 */
export function makeContract(spec, witnesses = {}, options = {}) {
  if (spec.format !== FORMAT) throw new Error(`unsupported contract format ${spec.format} (this executor reads ${FORMAT})`);
  for (const name of RESERVED_WITNESSES) {
    if (Object.hasOwn(witnesses, name)) throw new Error(`witness ${name} is built in and cannot be supplied`);
  }
  for (const name of Object.keys(witnesses)) {
    if (isCallWitness(name)) throw new Error(`witness ${name}: names starting with "${CALL_PREFIX}" are cross-contract calls`);
  }
  const { trace } = options;
  // `circuits` holds every exported circuit. Only those that touch the ledger
  // are proved; the rest run locally and have no ZKIR or keys.
  const circuits = {};
  const provableCircuits = {};
  for (const c of spec.circuits) {
    circuits[c.name] = async (context, ...args) => runCircuit(spec, c, witnesses, context, args, trace);
    if (c.proof) provableCircuits[c.name] = circuits[c.name];
  }

  /** Initial contract state: every field at its default, then the constructor, given `args`. */
  async function initialState(constructorContext, ...args) {
    const state = new rt.ContractState();
    let slots = rt.StateValue.newArray();
    for (const _ of spec.ledger) slots = slots.arrayPush(rt.StateValue.newNull());
    state.data = new rt.ChargedState(slots);
    for (const c of spec.circuits) if (c.proof) state.setOperation(c.name, new rt.ContractOperation());
    const context = rt.createCircuitContext({
      circuitId: 'constructor',
      contractAddress: rt.dummyContractAddress(),
      coinPublicKeyOrZswapState: constructorContext.initialZswapLocalState.coinPublicKey,
      contractState: state.data,
      privateState: constructorContext.initialPrivateState,
    });
    const defaults = emptyProofData();
    for (const f of spec.ledger) rt.queryLedgerState(context, defaults, initialOps(f));
    if (spec.constructor) {
      // The constructor body is a circuit run like any other, recording its own proof data.
      const ppd = emptyProofData();
      const rec = newRecord('constructor', ppd);
      try {
        const result = await execBody(spec, spec.constructor, witnesses, context, ppd, args, rec);
        try {
          ppd.output = alignedOfShape(spec.constructor.result, result);
        } catch (e) {
          rec.failure = { at: 'result', reason: errorText(e) };
          throw failedAt(spec.constructor, 'result', rec.failure.reason);
        }
      } catch (e) {
        rec.failure ??= { at: 'runtime', reason: errorText(e) };
        throw e;
      } finally {
        trace?.(rec);
      }
    } else if (args.length !== 0) throw new rt.CompactError('this contract has no constructor arguments');
    state.data = new rt.ChargedState(context.callContext.currentQueryContext.state.state);
    return {
      currentContractState: state,
      currentPrivateState: context.callContext.currentPrivateState,
      currentZswapLocalState: context.callContext.currentZswapLocalState,
    };
  }

  return {
    spec, witnesses, circuits, impureCircuits: provableCircuits, provableCircuits, initialState,
    /** The public state as JS values. */
    ledger: (state) => ledgerView(spec, state),
  };
}

/**
 * The module a caller's runtime loads for a Damp contract deployed at some
 * address: what `crossContractCall` reads off compactc's generated
 * `contract/index.js` (`Contract`, `circuitSignatures`, `expectedVk`), plus
 * `ledger` and `declaredInterfaces`. `expectedVk` maps each provable circuit
 * to the SHA-256 (lowercase hex) of its verifier key, as compactc records it;
 * the runtime refuses the call unless it equals the fingerprint of the key
 * deployed on chain. `options.trace` is passed to `makeContract`.
 */
export function contractModule(spec, expectedVk = {}, options = {}) {
  class Contract {
    constructor(witnesses = {}) {
      return makeContract(spec, witnesses, options);
    }
  }
  return {
    Contract,
    circuitSignatures: circuitSignatures(spec),
    expectedVk,
    declaredInterfaces: declaredInterfaces(spec),
    ledger: (state) => ledgerView(spec, state),
  };
}
