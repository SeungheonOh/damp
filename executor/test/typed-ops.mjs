// The typed layer of the executor (executor.mjs, "typed values"), operation by
// operation: every ZOp, every UnpackOp, the encoding of each of the 16 ZKIR
// types. Needs no compiler output.
//
//   1. Encodings: for every type, `encodeVal` / `decodeVal` round-trip, and the
//      transcript alignment the executor records agrees with compact-runtime's
//      own descriptor for the Compact type with that JS form (value, alignment,
//      and the field elements the runtime serializes it to), so values cross
//      the boundary as compactc's modules have them.
//   2. Each operation on sample values (and on the inputs where Lean's
//      `ZOp.eval` / `UnpackOp.eval` is `none`), against values computed
//      independently: BigInt arithmetic, the runtime's curve and foreign-field
//      functions, the Lean formulas of Damp/Crypto/Curves.lean ported here
//      (short Weierstrass), Node's `crypto` (SHA-256, SHA-512) and known
//      Keccak-256 vectors.
//   3. Midnight's real ZKIR checker (`check` of @midnightntwrk/zkir-v3) on a
//      synthetic circuit per case: the circuit takes the arguments as typed
//      inputs, runs the instruction, encodes the result and constrains it to
//      the executor's answer. It must accept that, reject the answer changed
//      in one element, and reject every case the executor rejects. The same
//      for what decodes as a typed input, private input, public input and
//      constant, and for a typed Bytes<N> read from the ledger.
//
// Usage: node test/typed-ops.mjs        (VERBOSE=1 prints every check)
//        TYPED_VECTORS=<dir> node test/typed-ops.mjs
//          also writes every circuit of part 3 with the checker's verdict as
//          vectors for the Lean evaluator:
//          .lake/build/bin/damp-semantics-test <dir>/vectors.json

import crypto from 'node:crypto';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { typed as T } from '../src/executor.mjs';
import { parsePreimage } from './preimage.mjs';
import { P, imm, atom, report, done, checkAll, writeVectors } from './typed-lib.mjs';

const ty = T.parseType;
const V = (type, js) => T.valOfJs(ty(type), js);
const M = T.FF_MODULUS;
const bigHex = (x) => (typeof x === 'bigint' ? `${x}n` : x);
const show = (x) => JSON.stringify(x, (_k, v) => (typeof v === 'bigint' ? `${v}` : v instanceof Uint8Array ? Buffer.from(v).toString('hex') : v));
const eqVals = (a, b) => (a === null || b === null ? a === b : T.valEq(a, b));
const eqList = (a, b) => (a === null || b === null ? a === b : a.length === b.length && a.every((x, i) => T.valEq(x, b[i])));

// ---------------------------------------------------------------- sample values

const bytes = (n, seed = 1) => Uint8Array.from({ length: n }, (_, i) => (i * 37 + seed * 11 + 1) & 0xff);
const J = rt.ecMulGenerator(5n), J2 = rt.ecMulGenerator(11n);
const K = rt.secp256k1MulGenerator(3n), K2 = rt.secp256k1MulGenerator(10n);
const R = rt.secp256r1MulGenerator(3n), R2 = rt.secp256r1MulGenerator(10n);
const C = rt.curve25519MulGenerator(3n), C2 = rt.curve25519MulGenerator(10n);
const ID = { x: 0n, y: 0n, identity: true };
const ED_ID = { x: 0n, y: 1n };

/** One or more JS values of every type. */
const SAMPLES = {
  'Scalar<BLS12-381>': [0n, 5n, P - 1n],
  Bool: [false, true],
  Byte: [0n, 200n, 255n],
  'Bytes<1>': [bytes(1)],
  'Bytes<5>': [bytes(5), new Uint8Array(5)],
  'Bytes<31>': [bytes(31)],
  'Bytes<32>': [bytes(32), Uint8Array.from({ length: 32 }, () => 0xff)],
  'Bytes<40>': [bytes(40)],
  'Bytes<62>': [bytes(62)],
  'Bytes<64>': [bytes(64)],
  'Point<Jubjub>': [J, ED_ID],
  'Scalar<Jubjub>': [0n, 7n, M['Scalar<Jubjub>'] - 1n],
  'Point<Secp256k1>': [K, ID],
  'Base<Secp256k1>': [0n, 1n, M['Base<Secp256k1>'] - 1n],
  'Scalar<Secp256k1>': [0n, 2n, M['Scalar<Secp256k1>'] - 1n],
  'Point<Secp256r1>': [R, ID],
  'Base<Secp256r1>': [0n, 3n, M['Base<Secp256r1>'] - 1n],
  'Scalar<Secp256r1>': [0n, 4n, M['Scalar<Secp256r1>'] - 1n],
  'Point<Curve25519>': [C, ED_ID],
  'Base<Curve25519>': [0n, 5n, M['Base<Curve25519>'] - 1n],
  'Scalar<Curve25519>': [0n, 6n, M['Scalar<Curve25519>'] - 1n],
};
/** The 16 ZKIR types (Bytes<N> once). */
const TYPES16 = ['Scalar<BLS12-381>', 'Bool', 'Byte', 'Bytes<5>', 'Point<Jubjub>', 'Scalar<Jubjub>', 'Point<Secp256k1>',
  'Base<Secp256k1>', 'Scalar<Secp256k1>', 'Point<Secp256r1>', 'Base<Secp256r1>', 'Scalar<Secp256r1>', 'Point<Curve25519>',
  'Base<Curve25519>', 'Scalar<Curve25519>', 'Bytes<64>'];

// ---------------------------------------------------------------- 1. encodings against the runtime's descriptors

const EMPTY = { value: [], alignment: [] };
/** The runtime's field encoding of an AlignedValue: serialized as a preimage's input, then parsed. */
const fieldsOf = (av) => parsePreimage(rt.proofDataIntoSerializedPreimage(av, EMPTY, [], [], 'x')).inputs;

const DESCRIPTORS = {
  'Scalar<BLS12-381>': rt.CompactTypeField, Bool: rt.CompactTypeBoolean, Byte: new rt.CompactTypeUnsignedInteger(255n, 1),
  'Point<Jubjub>': rt.CompactTypeJubjubPoint, 'Scalar<Jubjub>': rt.CompactTypeJubjubScalar,
  'Point<Secp256k1>': rt.CompactTypeSecp256k1Point, 'Base<Secp256k1>': rt.CompactTypeSecp256k1Base, 'Scalar<Secp256k1>': rt.CompactTypeSecp256k1Scalar,
  'Point<Secp256r1>': rt.CompactTypeSecp256r1Point, 'Base<Secp256r1>': rt.CompactTypeSecp256r1Base, 'Scalar<Secp256r1>': rt.CompactTypeSecp256r1Scalar,
  'Point<Curve25519>': rt.CompactTypeCurve25519Point, 'Base<Curve25519>': rt.CompactTypeCurve25519Base, 'Scalar<Curve25519>': rt.CompactTypeCurve25519Scalar,
};
const descriptorOf = (type) => DESCRIPTORS[type] ?? new rt.CompactTypeBytes(ty(type).n);
const jsEq = (a, b) => show(a) === show(b);

for (const [type, samples] of Object.entries(SAMPLES)) {
  const t = ty(type);
  for (const js of samples) {
    const label = `${type} ${show(js)}`.slice(0, 120);
    const v = T.valOfJs(t, js);
    const fs = T.encodeVal(v);
    report(fs !== null && fs.length === T.encodedWidth(t), `encode width ${label}`);
    report(eqVals(T.decodeVal(t, fs), v), `decode(encode) ${label}`);
    report(jsEq(T.jsOfVal(v), js.identity ? { x: 0n, y: 0n, identity: true } : js), `JS round trip ${label}`);
    const d = descriptorOf(type);
    const mine = T.alignedOfTyped(t, v);
    // In a transcript and in a ledger cell the runtime must turn what the executor records into exactly `encodeVal`.
    report(jsEq(fieldsOf(mine), fs), `aligned fields = encodeVal ${label}`, show({ runtime: fieldsOf(mine), lean: fs }));
    report(jsEq(mine.alignment, T.encodedAlign(t).map(atom)), `alignment = encodedAlign ${label}`);
    const theirs = { value: d.toValue(js), alignment: d.alignment() };
    if (t.k === 'bytes' && t.n > 31) {
      // A typed Bytes<N> over 31 bytes is one atom per element; the runtime's Bytes<N> (a native
      // `Ty.bytes`, a single atom) has the same elements in the opposite order, and the same bytes.
      report(jsEq(fieldsOf(theirs), [...fs].reverse()), `runtime Bytes<N> fields = encodeVal reversed ${label}`);
      report(mine.alignment.length === Math.ceil(t.n / 31) && mine.alignment.every((a, i) => a.value.length === Math.min(31, t.n - 31 * i)),
        `one atom per element ${label}`);
    } else {
      report(jsEq(mine, theirs), `aligned = runtime descriptor ${label}`, show({ mine, theirs }));
      report(jsEq(fieldsOf(theirs), fs), `runtime fields = encodeVal ${label}`);
    }
    report(jsEq(d.fromValue([...theirs.value]), T.jsOfVal(v)), `runtime fromValue = jsOfVal ${label}`);
    report(eqVals(T.decodeVal(t, fs), T.defaultVal(t)) === eqVals(v, T.defaultVal(t)), `default ${label}`);
  }
}
// Values that are not of their type.
const notOf = [
  ['Scalar<BLS12-381>', P], ['Scalar<BLS12-381>', 1], ['Bool', 1n], ['Byte', 256n], ['Bytes<5>', bytes(4)], ['Bytes<0>', new Uint8Array(0)],
  ['Scalar<Jubjub>', M['Scalar<Jubjub>']], ['Base<Secp256k1>', M['Base<Secp256k1>']], ['Scalar<Curve25519>', -1n],
  ['Point<Secp256k1>', { x: 1n, y: 2n }], ['Point<Jubjub>', { x: P, y: 1n }],
];
for (const [type, js] of notOf) {
  let threw = false;
  try { T.valOfJs(ty(type), js); } catch (e) { threw = e instanceof rt.CompactError; }
  report(threw, `not a ${type}: ${show(js)}`);
}
// Field elements that do not decode (Lean's `decodeVal` is `none`).
const W = M['Base<Secp256k1>'];
const undecodable = [
  ['Bool', [2n]], ['Byte', [256n]], ['Bytes<5>', [1n << 40n]], ['Bytes<32>', [1n, 256n]], ['Bytes<0>', [0n]],
  ['Point<Jubjub>', [1n, 2n]], ['Scalar<Jubjub>', [M['Scalar<Jubjub>']]],
  ['Base<Secp256k1>', [1n << 192n, 0n]], ['Base<Secp256k1>', [(W - 1n) & ((1n << 192n) - 1n), ((W - 1n) >> 192n) + 1n]],
  ['Point<Secp256k1>', [...T.encodeVal(V('Base<Secp256k1>', 0n)), ...T.encodeVal(V('Base<Secp256k1>', 0n)), 0n]],
  ['Point<Secp256k1>', [...T.encodeVal(V('Base<Secp256k1>', 1n)), ...T.encodeVal(V('Base<Secp256k1>', 0n)), 1n]],
  ['Point<Secp256k1>', [...T.encodeVal(V('Point<Secp256k1>', K)).slice(0, 4), 2n]],
  ['Point<Curve25519>', [...T.encodeVal(V('Base<Curve25519>', 1n)), ...T.encodeVal(V('Base<Curve25519>', 2n))]],
  ['Point<Secp256r1>', [0n, 0n, 0n, 0n, 1n]],   // the identity flag, the coordinates not the encoding of 0
  ['Scalar<Jubjub>', [1n << 252n]], ['Scalar<Jubjub>', [P - 1n]],
];
// Points on a twisted Edwards curve outside its prime-order subgroup: the 7 points of order 2, 4
// and 8, and a subgroup point moved by each of them. None is a value of the point type.
const mp = (p, a) => ((a % p) + p) % p;
const powm = (p, b, e) => { let r = 1n; b = mp(p, b); for (; e > 0n; e >>= 1n) { if (e & 1n) r = r * b % p; b = b * b % p; } return r; };
const invm = (p, a) => powm(p, a, p - 2n);
/** A square root modulo a prime (Tonelli–Shanks), or null. */
function sqrtm(p, a) {
  a = mp(p, a);
  if (a === 0n) return 0n;
  if (powm(p, a, (p - 1n) / 2n) !== 1n) return null;
  let q = p - 1n, s = 0n;
  while (q % 2n === 0n) { q /= 2n; s++; }
  let z = 2n;
  while (powm(p, z, (p - 1n) / 2n) !== p - 1n) z++;
  let m = s, c = powm(p, z, q), t = powm(p, a, q), r = powm(p, a, (q + 1n) / 2n);
  while (t !== 1n) {
    let i = 0n;
    for (let tt = t; tt !== 1n; tt = tt * tt % p) i++;
    const b = powm(p, c, 1n << (m - i - 1n));
    m = i; c = b * b % p; t = t * c % p; r = r * b % p;
  }
  return r;
}
const ED_ORDER = { Jubjub: M['Scalar<Jubjub>'], Curve25519: M['Scalar<Curve25519>'] };
/** The 8 points of order dividing 8: the multiples of the order's multiple of a curve point not in the subgroup. */
function torsion(c) {
  const pm = T.ED[c], { p, d } = pm;
  for (let y = 2n; ; y++) {
    const x = sqrtm(p, (y * y - 1n) * invm(p, 1n + d * y * y % p));
    if (x === null) continue;
    const t = T.edMul(pm, [x, y], ED_ORDER[c]);
    const t4 = T.edMul(pm, t, 4n);
    if (t4[0] === 0n && t4[1] === 1n) continue;   // of order below 8
    return Array.from({ length: 8 }, (_, i) => T.edMul(pm, t, BigInt(i)));
  }
}
const edPt = (c, [x, y]) => ({ t: 'point', c, x, y, id: false });
/** [name, point] for each curve: outside the subgroup, on the curve. */
const OUTSIDE = {};
for (const [c, G] of [['Jubjub', J], ['Curve25519', C]]) {
  const tor = torsion(c);
  report(tor[0][0] === 0n && tor[0][1] === 1n && tor[4][0] === 0n && tor[4][1] === T.ED[c].p - 1n && tor[2][1] === 0n,
    `${c}: torsion points (identity, (0, -1) of order 2, a point of order 4 with y = 0)`);
  OUTSIDE[c] = [];
  tor.slice(1).forEach((t, i) => {
    OUTSIDE[c].push([`torsion point ${i + 1} (order ${[8, 4, 8, 2, 8, 4, 8][i]})`, t]);
    OUTSIDE[c].push([`subgroup point + torsion point ${i + 1}`, T.edAdd(T.ED[c], [G.x, G.y], t)]);
  });
  const byOrder = T.edMul(T.ED[c], [G.x, G.y], ED_ORDER[c]);
  report(T.edInSubgroup(T.ED[c], G.x, G.y) && T.edInSubgroup(T.ED[c], 0n, 1n) && byOrder[0] === 0n && byOrder[1] === 1n,
    `${c}: a multiple of the generator and the identity are in the subgroup`);
  for (const [name, q] of OUTSIDE[c]) {
    const viaLean = T.edMul(T.ED[c], q, ED_ORDER[c]);   // Lean's `edInSubgroup` by its own formula
    report(!T.edInSubgroup(T.ED[c], q[0], q[1]) && !(viaLean[0] === 0n && viaLean[1] === 1n), `${c}: ${name} is on the curve, outside the subgroup`);
    undecodable.push([`Point<${c}>`, T.encodeVal(edPt(c, q))]);
  }
}
for (const [type, xs] of undecodable) report(T.decodeVal(ty(type), xs) === null, `does not decode: ${type} [${xs}]`);

// ---------------------------------------------------------------- 2. operations, against independent values

// Short Weierstrass and twisted Edwards arithmetic as Damp/Crypto/Curves.lean writes it.
function swAdd({ p, a }, [x1, y1, i1], [x2, y2, i2]) {
  if (i1) return [x2, y2, i2];
  if (i2) return [x1, y1, i1];
  let lam;
  if (x1 === x2) {
    if (y1 !== y2 || y1 === 0n) return [0n, 0n, true];
    lam = mp(p, 3n * x1 * x1 + a) * invm(p, 2n * y1) % p;
  } else lam = mp(p, y2 - y1) * invm(p, mp(p, x2 - x1)) % p;
  const x3 = mp(p, lam * lam - x1 - x2);
  return [x3, mp(p, lam * (x1 - x3) - y1), false];
}
function swMul(pm, pt, s) {
  let acc = [0n, 0n, true], base = pt;
  for (let k = s; k > 0n; k >>= 1n) { if (k & 1n) acc = swAdd(pm, acc, base); base = swAdd(pm, base, base); }
  return acc;
}
const swV = (c, [x, y, id]) => ({ t: 'point', c, x, y, id });
const swOf = (q) => [q.x, q.y, q.identity];
const edV = (c, [x, y]) => ({ t: 'point', c, x, y, id: false });
const ff = (w, x) => ({ t: 'ff', w, x });
const bs = (arr) => ({ t: 'bytes', bs: Array.from(arr) });
const B = (b) => ({ t: 'bool', b });
const leInt = (arr) => [...arr].reverse().reduce((acc, b) => acc * 256n + BigInt(b), 0n);
const le32 = (x) => Array.from({ length: 32 }, (_, i) => Number((x >> BigInt(8 * i)) & 0xffn));
const be32 = (x) => le32(x).reverse();
/** The compressed form of a twisted Edwards point: y little-endian, the parity of x in the top bit. */
const compressEd = (q) => le32(q.y + ((q.x & 1n) << 255n));
/** SEC1 compressed form; the identity is 33 zero bytes. */
const sec1 = (q) => (q.identity ? new Array(33).fill(0) : [2 + Number(q.y & 1n), ...be32(q.x)]);
/** For each Edwards curve a y below p with no point; for each Weierstrass curve an x with none, and a small one with a point. */
const noY = {}, noX = {}, smallX = {};
for (const c of ['Jubjub', 'Curve25519']) {
  const { p, d } = T.ED[c];
  for (let y = 2n; ; y++) if (sqrtm(p, (y * y - 1n) * invm(p, 1n + d * y * y % p)) === null) { noY[c] = y; break; }
}
for (const c of ['Secp256k1', 'Secp256r1']) {
  const { p, a, b } = T.SW[c];
  for (let x = 1n; noX[c] === undefined || smallX[c] === undefined; x++) {
    const y = sqrtm(p, x * x * x + a * x + b);
    if (y === null) noX[c] ??= x; else smallX[c] ??= [x, y];
  }
}
const GEN = {
  Secp256k1: [0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798n, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8n, false],
  Secp256r1: [0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296n, 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5n, false],
};
const ED_GEN = {
  Jubjub: [28336281903124990867587793011069573392383982287722241916350956173377953689573n, 39385640392217313770878525135509063452020585410343666726093009378539878503883n],
  Curve25519: [15112221349535400772501151409588531511454012693041857206046113283949847762202n, 46316835694926478169428394003475163141307993866256225615783033603165251855960n],
};

/** `Crypto.binaryRepr`, written again from Damp/Crypto/Prims.lean: null where it is `none`. */
function binaryRepr(align, xs) {
  const out = [];
  let k = 0;
  for (const a of align) {
    if (a.kind === 'compress') return null;
    if (a.kind === 'field') { if (k >= xs.length) return null; out.push(...le32(xs[k++])); continue; }
    const n = a.length, stray = n % 31, chunks = Math.floor(n / 31);
    if (xs.length - k < chunks + (stray ? 1 : 0)) return null;
    let strayBytes = [];
    if (stray) { const f = xs[k++]; if (f >= 1n << BigInt(8 * stray)) return null; strayBytes = le32(f).slice(0, stray); }
    const full = xs.slice(k, k + chunks); k += chunks;
    if (!full.every((f) => f < 1n << 248n)) return null;
    for (const f of [...full].reverse()) out.push(...le32(f).slice(0, 31));
    out.push(...strayBytes);
  }
  return out;
}
const nodeHash = (alg, arr) => Array.from(crypto.createHash(alg).update(Uint8Array.from(arr)).digest());

// Keccak-256 known vectors (the empty string and "abc").
const KECCAK_EMPTY = 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470';
const KECCAK_ABC = '4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45';

/**
 * Cases: { name, op, args: [[type, js]...], expect } for a ZOp (expect a Value
 * or null for `none`), or { name, unpack, args: [[type, js]], expect: [Value...] | null }.
 */
const cases = [];
const zop = (name, op, args, expect, opts = {}) => cases.push({ name, op, args, expect, ...opts });
const unpack = (name, kind, arg, expect) => cases.push({ name, unpack: kind, args: [arg], expect });
const N = 'Scalar<BLS12-381>';
const FFS = ['Scalar<Jubjub>', 'Base<Secp256k1>', 'Scalar<Secp256k1>', 'Base<Secp256r1>', 'Scalar<Secp256r1>', 'Base<Curve25519>', 'Scalar<Curve25519>'];

/** The runtime's foreign-field functions, for the independent values (Scalar<Jubjub> by BigInt). */
const rtFF = (w, op) => {
  if (w === 'Scalar<Jubjub>') {
    const p = M[w];
    return { add: (a, b) => (a + b) % p, mul: (a, b) => (a * b) % p, neg: (a) => mp(p, -a), inv: (a) => invm(p, a) }[op];
  }
  const m = /^(Base|Scalar)<(\w+)>$/.exec(w);
  const lc = m[2].charAt(0).toLowerCase() + m[2].slice(1);
  return rt[`${lc}${m[1]}${op.charAt(0).toUpperCase()}${op.slice(1)}`];
};

// copy, loadConstant
zop('copy point', { kind: 'copy' }, [['Point<Secp256k1>', K]], V('Point<Secp256k1>', K));
zop('copy two args', { kind: 'copy' }, [[N, 1n], [N, 2n]], null, { noZkir: true });   // no ZKIR instruction has this form
for (const type of TYPES16) {
  const js = SAMPLES[type]?.at(-1) ?? bytes(ty(type).n);
  const v = V(type, js);
  zop(`loadConstant ${type}`, { kind: 'loadConstant', type, encoding: T.encodeVal(v).map(String) }, [], v);
}
zop('loadConstant negative immediate', { kind: 'loadConstant', type: N, encoding: ['-1'] }, [], P - 1n);
zop('loadConstant wrong width', { kind: 'loadConstant', type: 'Point<Jubjub>', encoding: ['0'] }, [], null);
zop('loadConstant off curve', { kind: 'loadConstant', type: 'Point<Jubjub>', encoding: ['1', '2'] }, [], null);
zop('loadConstant Bool 2', { kind: 'loadConstant', type: 'Bool', encoding: ['2'] }, [], null);
zop('loadConstant Bytes<0>', { kind: 'loadConstant', type: 'Bytes<0>', encoding: ['0'] }, [], null);
zop('loadConstant Bytes<32>, one element', { kind: 'loadConstant', type: 'Bytes<32>', encoding: ['1'] }, [], null);
zop('loadConstant Bytes<32>, three elements', { kind: 'loadConstant', type: 'Bytes<32>', encoding: ['1', '2', '0'] }, [], null);
zop('loadConstant Scalar<Jubjub>, two elements', { kind: 'loadConstant', type: 'Scalar<Jubjub>', encoding: ['5', '0'] }, [], null);
zop('loadConstant Scalar<Jubjub> 2^252', { kind: 'loadConstant', type: 'Scalar<Jubjub>', encoding: [String(1n << 252n)] }, [], null);
zop('loadConstant native, two elements', { kind: 'loadConstant', type: N, encoding: ['1', '2'] }, [], null);
zop('loadConstant Point<Secp256k1>, six elements', { kind: 'loadConstant', type: 'Point<Secp256k1>', encoding: [...T.encodeVal(V('Point<Secp256k1>', K)), 0n].map(String) }, [], null);
zop('loadConstant Point<Secp256k1>, the identity flag alone', { kind: 'loadConstant', type: 'Point<Secp256k1>', encoding: ['1'] }, [], null);
zop('loadConstant Point<Secp256k1>, the identity flag on a point', { kind: 'loadConstant', type: 'Point<Secp256k1>', encoding: [...T.encodeVal(V('Point<Secp256k1>', K)).slice(0, 4), 1n].map(String) }, [], null);
zop('copy bytes', { kind: 'copy' }, [['Bytes<40>', bytes(40)]], bs(bytes(40)));
zop('copy Bool', { kind: 'copy' }, [['Bool', true]], B(true));
// condSelect
for (const [type, a, b] of [[N, 3n, 9n], ['Bool', true, false], ['Byte', 1n, 2n], ['Point<Jubjub>', J, J2], ['Point<Secp256k1>', K, ID],
  ['Point<Curve25519>', C, C2], ['Scalar<Secp256r1>', 5n, 6n]]) {
  for (const c of [0n, 1n]) zop(`condSelect ${type} ${c}`, { kind: 'condSelect' }, [[N, c], [type, a], [type, b]], V(type, c === 1n ? a : b));
}
zop('condSelect condition 2', { kind: 'condSelect' }, [[N, 2n], [N, 1n], [N, 2n]], null);
zop('condSelect Bool condition', { kind: 'condSelect' }, [['Bool', true], [N, 1n], [N, 2n]], null);
zop('condSelect two curves', { kind: 'condSelect' }, [[N, 1n], ['Point<Jubjub>', J], ['Point<Curve25519>', C]], null);
zop('condSelect two fields', { kind: 'condSelect' }, [[N, 1n], ['Base<Secp256k1>', 1n], ['Scalar<Secp256k1>', 1n]], null);
for (const n of [1, 5, 32, 40]) {
  for (const c of [0n, 1n]) zop(`condSelect Bytes<${n}> ${c}`, { kind: 'condSelect' }, [[N, c], [`Bytes<${n}>`, bytes(n)], [`Bytes<${n}>`, bytes(n, 2)]], bs(bytes(n, c === 1n ? 1 : 2)));
}
zop('condSelect bytes of two lengths', { kind: 'condSelect' }, [[N, 1n], ['Bytes<2>', bytes(2)], ['Bytes<3>', bytes(3)]], null);
zop('condSelect Byte and Bytes<1>', { kind: 'condSelect' }, [[N, 1n], ['Byte', 7n], ['Bytes<1>', bytes(1)]], null);
zop('condSelect Bool and native', { kind: 'condSelect' }, [[N, 1n], ['Bool', true], [N, 1n]], null);
// testEq
for (const [type, a, b] of [[N, 3n, 3n], [N, 3n, 4n], ['Bool', true, true], ['Bool', true, false], ['Byte', 7n, 8n], ['Bytes<64>', bytes(64), bytes(64)],
  ['Bytes<64>', bytes(64), bytes(64, 2)], ['Point<Jubjub>', J, J], ['Point<Jubjub>', J, J2], ['Point<Secp256k1>', ID, ID], ['Point<Secp256k1>', K, ID],
  ['Point<Curve25519>', C, C], ['Base<Curve25519>', 1n, 2n], ['Scalar<Jubjub>', 7n, 7n]]) {
  zop(`testEq ${type} ${show(a) === show(b)}`, { kind: 'testEq' }, [[type, a], [type, b]], show(a) === show(b) ? 1n : 0n);
}
zop('testEq bytes of two lengths', { kind: 'testEq' }, [['Bytes<5>', bytes(5)], ['Bytes<31>', bytes(31)]], 0n);
zop('testEq bytes, one a prefix of the other', { kind: 'testEq' }, [['Bytes<1>', bytes(1)], ['Bytes<2>', Uint8Array.from([bytes(1)[0], 0])]], 0n);
zop('testEq Byte and Bytes<1>', { kind: 'testEq' }, [['Byte', 7n], ['Bytes<1>', Uint8Array.from([7])]], null);
zop('testEq native and Bool', { kind: 'testEq' }, [[N, 1n], ['Bool', true]], null);
zop('testEq Byte equal', { kind: 'testEq' }, [['Byte', 7n], ['Byte', 7n]], 1n);
zop('testEq Curve25519 identity', { kind: 'testEq' }, [['Point<Curve25519>', ED_ID], ['Point<Curve25519>', ED_ID]], 1n);
zop('testEq Jubjub and Curve25519 identities', { kind: 'testEq' }, [['Point<Jubjub>', ED_ID], ['Point<Curve25519>', ED_ID]], null);
zop('testEq two curves', { kind: 'testEq' }, [['Point<Secp256k1>', ID], ['Point<Secp256r1>', ID]], null);
zop('testEq two fields', { kind: 'testEq' }, [['Base<Secp256k1>', 1n], ['Base<Secp256r1>', 1n]], null);
// add, mul, neg, inv on native and field values
zop('add native wraps', { kind: 'add' }, [[N, P - 1n], [N, 2n]], 1n);
zop('mul native', { kind: 'mul' }, [[N, P - 1n], [N, P - 1n]], 1n);
zop('neg native 0', { kind: 'neg' }, [[N, 0n]], 0n);
zop('neg native', { kind: 'neg' }, [[N, 1n]], P - 1n);
zop('inv native', { kind: 'inv' }, [[N, 2n]], invm(P, 2n));
zop('inv native 0', { kind: 'inv' }, [[N, 0n]], null);
zop('neg Bool', { kind: 'neg' }, [['Bool', true]], B(false));
for (const w of FFS) {
  const p = M[w], a = p - 2n, b = p - 3n;
  zop(`add ${w}`, { kind: 'add' }, [[w, a], [w, b]], ff(w, rtFF(w, 'add')(a, b)));
  zop(`mul ${w}`, { kind: 'mul' }, [[w, a], [w, b]], ff(w, rtFF(w, 'mul')(a, b)));
  zop(`neg ${w}`, { kind: 'neg' }, [[w, a]], ff(w, rtFF(w, 'neg')(a)));
  zop(`neg ${w} 0`, { kind: 'neg' }, [[w, 0n]], ff(w, 0n));
  zop(`inv ${w}`, { kind: 'inv' }, [[w, a]], ff(w, rtFF(w, 'inv')(a)));
  zop(`inv ${w} 0`, { kind: 'inv' }, [[w, 0n]], null);
  report(mp(p, a + b) === rtFF(w, 'add')(a, b) && mp(p, a * b) === rtFF(w, 'mul')(a, b) && invm(p, a) === rtFF(w, 'inv')(a),
    `runtime ${w} arithmetic = BigInt modular arithmetic`);
}
zop('add two fields', { kind: 'add' }, [['Base<Secp256k1>', 1n], ['Scalar<Secp256k1>', 1n]], null);
zop('add native and field', { kind: 'add' }, [[N, 1n], ['Scalar<Jubjub>', 1n]], null);
zop('add Bool', { kind: 'add' }, [['Bool', true], ['Bool', true]], null);
zop('add Byte', { kind: 'add' }, [['Byte', 1n], ['Byte', 2n]], null);
zop('add bytes', { kind: 'add' }, [['Bytes<5>', bytes(5)], ['Bytes<5>', bytes(5)]], null);
zop('mul Bool', { kind: 'mul' }, [['Bool', true], ['Bool', true]], null);
zop('mul Byte', { kind: 'mul' }, [['Byte', 1n], ['Byte', 2n]], null);
zop('neg Byte', { kind: 'neg' }, [['Byte', 1n]], null);
zop('neg Bool false', { kind: 'neg' }, [['Bool', false]], B(true));
zop('inv Byte', { kind: 'inv' }, [['Byte', 1n]], null);
zop('inv point', { kind: 'inv' }, [['Point<Jubjub>', J]], null);
zop('mul points', { kind: 'mul' }, [['Point<Jubjub>', J], ['Point<Jubjub>', J]], null);
zop('neg bytes', { kind: 'neg' }, [['Bytes<5>', bytes(5)]], null);
zop('inv Bool', { kind: 'inv' }, [['Bool', true]], null);
// Points: add, neg, ecMul, ecMulGen, against the runtime and the Lean formulas.
{
  const jA = T.edAdd(T.ED.Jubjub, [J.x, J.y], [J2.x, J2.y]);
  const rA = rt.ecAdd(J, J2);
  report(jA[0] === rA.x && jA[1] === rA.y, 'Jubjub: Lean edAdd = runtime ecAdd');
  const jM = T.edMul(T.ED.Jubjub, [J.x, J.y], 12345n), rM = rt.ecMul(J, 12345n);
  report(jM[0] === rM.x && jM[1] === rM.y, 'Jubjub: Lean edMul = runtime ecMul');
  const g = T.edMul(T.ED.Jubjub, ED_GEN.Jubjub, 5n);
  report(g[0] === J.x && g[1] === J.y, 'Jubjub: Lean generator = runtime ecMulGenerator');
  const cA = T.edAdd(T.ED.Curve25519, [C.x, C.y], [C2.x, C2.y]), crA = rt.curve25519Add(C, C2);
  report(cA[0] === crA.x && cA[1] === crA.y, 'Curve25519: Lean edAdd = runtime curve25519Add');
  const cg = T.edMul(T.ED.Curve25519, ED_GEN.Curve25519, 3n);
  report(cg[0] === C.x && cg[1] === C.y, 'Curve25519: Lean generator = runtime curve25519MulGenerator');
  for (const [c, P1, P2] of [['Secp256k1', K, K2], ['Secp256r1', R, R2]]) {
    const pm = T.SW[c];
    const add = rt[`${c.toLowerCase()}Add`];
    report(show(swAdd(pm, swOf(P1), swOf(P2))) === show(swOf(add(P1, P2))), `${c}: Lean swAdd = runtime add`);
    report(show(swMul(pm, GEN[c], 3n)) === show(swOf(P1)), `${c}: Lean generator = runtime mulGenerator`);
  }
}
const pt = (type, js) => V(type, js);
zop('add Jubjub', { kind: 'add' }, [['Point<Jubjub>', J], ['Point<Jubjub>', J2]], pt('Point<Jubjub>', rt.ecAdd(J, J2)));
zop('add Jubjub identity', { kind: 'add' }, [['Point<Jubjub>', J], ['Point<Jubjub>', ED_ID]], pt('Point<Jubjub>', J));
zop('neg Jubjub', { kind: 'neg' }, [['Point<Jubjub>', J]], pt('Point<Jubjub>', rt.ecNeg(J)));
zop('ecMul Jubjub', { kind: 'ecMul' }, [['Point<Jubjub>', J], ['Scalar<Jubjub>', 12345n]], pt('Point<Jubjub>', rt.ecMul(J, 12345n)));
zop('ecMul Jubjub by 0', { kind: 'ecMul' }, [['Point<Jubjub>', J], ['Scalar<Jubjub>', 0n]], pt('Point<Jubjub>', ED_ID));
zop('ecMulGen Jubjub', { kind: 'ecMulGen' }, [['Scalar<Jubjub>', 5n]], pt('Point<Jubjub>', J));
zop('ecMul Jubjub by a native', { kind: 'ecMul' }, [['Point<Jubjub>', J], [N, 5n]], null);
zop('ecMul Jubjub by Scalar<Secp256k1>', { kind: 'ecMul' }, [['Point<Jubjub>', J], ['Scalar<Secp256k1>', 5n]], null);
zop('ecMulGen of a base field element', { kind: 'ecMulGen' }, [['Base<Secp256k1>', 5n]], null);
zop('ecMulGen of a native', { kind: 'ecMulGen' }, [[N, 5n]], null);
zop('ecMul of a scalar', { kind: 'ecMul' }, [['Scalar<Jubjub>', 1n], ['Scalar<Jubjub>', 1n]], null);
for (const [c, P1, P2] of [['Secp256k1', K, K2], ['Secp256r1', R, R2]]) {
  const type = `Point<${c}>`, pm = T.SW[c], sc = `Scalar<${c}>`;
  zop(`add ${c}`, { kind: 'add' }, [[type, P1], [type, P2]], swV(c, swAdd(pm, swOf(P1), swOf(P2))));
  zop(`add ${c} doubling`, { kind: 'add' }, [[type, P1], [type, P1]], swV(c, swAdd(pm, swOf(P1), swOf(P1))));
  zop(`add ${c} identity`, { kind: 'add' }, [[type, ID], [type, P1]], pt(type, P1));
  zop(`add ${c} P + -P`, { kind: 'add' }, [[type, P1], [type, { ...P1, y: pm.p - P1.y }]], pt(type, ID));
  zop(`neg ${c}`, { kind: 'neg' }, [[type, P1]], swV(c, [P1.x, pm.p - P1.y, false]));
  zop(`neg ${c} identity`, { kind: 'neg' }, [[type, ID]], pt(type, ID));
  zop(`ecMul ${c}`, { kind: 'ecMul' }, [[type, P1], [sc, 987654321n]], swV(c, swMul(pm, swOf(P1), 987654321n)));
  zop(`ecMul ${c} identity`, { kind: 'ecMul' }, [[type, ID], [sc, 7n]], pt(type, ID));
  zop(`ecMul ${c} by 0`, { kind: 'ecMul' }, [[type, P1], [sc, 0n]], pt(type, ID));
  zop(`ecMul ${c} by n-1`, { kind: 'ecMul' }, [[type, P1], [sc, M[sc] - 1n]], swV(c, [P1.x, pm.p - P1.y, false]));
  zop(`ecMulGen ${c}`, { kind: 'ecMulGen' }, [[sc, 10n]], swV(c, swMul(pm, GEN[c], 10n)));
  zop(`ecMul ${c} by its base field`, { kind: 'ecMul' }, [[type, P1], [`Base<${c}>`, 3n]], null);
}
zop('add Secp256k1 and Secp256r1', { kind: 'add' }, [['Point<Secp256k1>', K], ['Point<Secp256r1>', R]], null);
zop('add Curve25519', { kind: 'add' }, [['Point<Curve25519>', C], ['Point<Curve25519>', C2]], edV('Curve25519', T.edAdd(T.ED.Curve25519, [C.x, C.y], [C2.x, C2.y])));
zop('neg Curve25519', { kind: 'neg' }, [['Point<Curve25519>', C]], edV('Curve25519', [T.ED.Curve25519.p - C.x, C.y]));
zop('ecMul Curve25519', { kind: 'ecMul' }, [['Point<Curve25519>', C], ['Scalar<Curve25519>', 99n]], edV('Curve25519', T.edMul(T.ED.Curve25519, [C.x, C.y], 99n)));
zop('ecMulGen Curve25519', { kind: 'ecMulGen' }, [['Scalar<Curve25519>', 3n]], pt('Point<Curve25519>', C));
zop('ecMulGen Curve25519 0', { kind: 'ecMulGen' }, [['Scalar<Curve25519>', 0n]], pt('Point<Curve25519>', ED_ID));
// not, reconstituteField
zop('not 0', { kind: 'not' }, [[N, 0n]], 1n);
zop('not 1', { kind: 'not' }, [[N, 1n]], 0n);
zop('not 2', { kind: 'not' }, [[N, 2n]], null);
zop('not Bool', { kind: 'not' }, [['Bool', true]], null);
zop('not Byte', { kind: 'not' }, [['Byte', 1n]], null);
zop('reconstituteField 8', { kind: 'reconstituteField', bits: 8 }, [[N, 3n], [N, 5n]], 3n * 256n + 5n);
zop('reconstituteField 248', { kind: 'reconstituteField', bits: 248 }, [[N, 7n], [N, (1n << 248n) - 1n]], (7n << 248n) + (1n << 248n) - 1n);
zop('reconstituteField modulus too big', { kind: 'reconstituteField', bits: 8 }, [[N, 3n], [N, 256n]], null);
zop('reconstituteField past p', { kind: 'reconstituteField', bits: 248 }, [[N, 1n << 7n], [N, 0n]], null);
zop('reconstituteField 249 bits', { kind: 'reconstituteField', bits: 249 }, [[N, 0n], [N, 0n]], null);
zop('reconstituteField 0 bits', { kind: 'reconstituteField', bits: 0 }, [[N, 5n], [N, 0n]], null);
zop('reconstituteField 0 bits of 0', { kind: 'reconstituteField', bits: 0 }, [[N, 0n], [N, 0n]], null);
zop('reconstituteField 1 bit', { kind: 'reconstituteField', bits: 1 }, [[N, 5n], [N, 1n]], 11n);
zop('reconstituteField 1 bit, modulus 2', { kind: 'reconstituteField', bits: 1 }, [[N, 5n], [N, 2n]], null);
zop('reconstituteField to p - 1', { kind: 'reconstituteField', bits: 8 }, [[N, (P - 1n) >> 8n], [N, (P - 1n) & 0xffn]], P - 1n);
zop('reconstituteField to p', { kind: 'reconstituteField', bits: 8 }, [[N, P >> 8n], [N, P & 0xffn]], null);
// byte hashes
const HASH_ALIGNS = [
  [[{ kind: 'field' }, { kind: 'bytes', length: 5 }], [P - 1n, 0x0102030405n]],
  [[{ kind: 'bytes', length: 40 }], [0x0a0bn, (1n << 248n) - 1n]],
  [[{ kind: 'bytes', length: 24 }, { kind: 'bytes', length: 8 }, { kind: 'field' }], [123n, 45n, 6n, 7n]],   // one element left over: ignored
  [[], []],
];
for (const [align, xs] of HASH_ALIGNS) {
  const repr = binaryRepr(align, xs);
  const args = xs.map((x) => [N, x]);
  zop(`persistent ${show(align)}`, { kind: 'byteHash', hash: 'persistent', align }, args, bs(nodeHash('sha256', repr)));
  zop(`sha512 ${show(align)}`, { kind: 'byteHash', hash: 'sha512', align }, args, bs(nodeHash('sha512', repr)));
  // keccak: the runtime's own, which must give the known vectors below
  zop(`keccak256 ${show(align)}`, { kind: 'byteHash', hash: 'keccak256', align }, args,
    bs(rt.keccak256({ alignment: () => [{ tag: 'atom', value: { tag: 'bytes', length: repr.length } }], toValue: () => [Uint8Array.from(repr)] }, null)));
}
zop('keccak256 of nothing (known vector)', { kind: 'byteHash', hash: 'keccak256', align: [] }, [], bs(Buffer.from(KECCAK_EMPTY, 'hex')));
zop('keccak256 "abc" (known vector)', { kind: 'byteHash', hash: 'keccak256', align: [{ kind: 'bytes', length: 3 }] }, [[N, leInt(Buffer.from('abc'))]], bs(Buffer.from(KECCAK_ABC, 'hex')));
zop('sha512 "abc" (Node)', { kind: 'byteHash', hash: 'sha512', align: [{ kind: 'bytes', length: 3 }] }, [[N, leInt(Buffer.from('abc'))]], bs(nodeHash('sha512', Buffer.from('abc'))));
for (const hash of ['persistent', 'keccak256', 'sha512']) {
  zop(`${hash} element too big for its atom`, { kind: 'byteHash', hash, align: [{ kind: 'bytes', length: 2 }] }, [[N, 1n << 16n]], null);
  zop(`${hash} too few elements`, { kind: 'byteHash', hash, align: [{ kind: 'field' }, { kind: 'field' }] }, [[N, 1n]], null);
  zop(`${hash} compress`, { kind: 'byteHash', hash, align: [{ kind: 'compress' }] }, [[N, 1n]], null);
  zop(`${hash} of a typed value`, { kind: 'byteHash', hash, align: [{ kind: 'field' }] }, [['Scalar<Jubjub>', 1n]], null);
}
// A typed Bytes<N> hashed under its own alignment (one atom per element of its encoding) is the hash of
// its bytes, as a native Bytes<N> (one atom, the elements in the opposite order) is.
for (const n of [20, 40, 62, 64]) {
  const b = bytes(n, 6), t = ty(`Bytes<${n}>`), fs = T.encodeVal(V(`Bytes<${n}>`, b));
  for (const [hash, alg] of [['persistent', 'sha256'], ['sha512', 'sha512']]) {
    zop(`${hash} of a typed Bytes<${n}> under its alignment`, { kind: 'byteHash', hash, align: T.encodedAlign(t) }, fs.map((x) => [N, x]), bs(nodeHash(alg, b)));
    zop(`${hash} of the same elements reversed under bytes ${n}`, { kind: 'byteHash', hash, align: [{ kind: 'bytes', length: n }] }, [...fs].reverse().map((x) => [N, x]), bs(nodeHash(alg, b)));
  }
}
// bytes
const b40 = bytes(40), b32 = bytes(32, 3), b5 = bytes(5, 4);
zop('bytesFromNatives 40', { kind: 'bytesFromNatives', length: 40 }, [[N, leInt(b40.slice(0, 31))], [N, leInt(b40.slice(31))]], bs(b40));
zop('bytesFromNatives 5', { kind: 'bytesFromNatives', length: 5 }, [[N, leInt(b5)]], bs(b5));
zop('bytesFromNatives 5, too big', { kind: 'bytesFromNatives', length: 5 }, [[N, 1n << 40n]], null);
zop('bytesFromNatives 40, one limb', { kind: 'bytesFromNatives', length: 40 }, [[N, 1n]], null);
zop('bytesFromNatives 5, two limbs', { kind: 'bytesFromNatives', length: 5 }, [[N, 1n], [N, 1n]], null);
zop('bytesFromNatives 0', { kind: 'bytesFromNatives', length: 0 }, [], null);
zop('bytesFromNatives 0 of one limb', { kind: 'bytesFromNatives', length: 0 }, [[N, 0n]], null);
zop('bytesFromNatives 31, limb of 2^248', { kind: 'bytesFromNatives', length: 31 }, [[N, 1n << 248n]], null);
zop('bytesFromNatives 62', { kind: 'bytesFromNatives', length: 62 }, [[N, 1n], [N, (1n << 248n) - 1n]], bs([1, ...new Array(30).fill(0), ...new Array(31).fill(255)]));
for (const kind of ['toBytes', 'intoBytes32']) {
  zop(`${kind} native`, { kind }, [[N, P - 1n]], bs(le32(P - 1n)));
  for (const w of FFS) zop(`${kind} ${w}`, { kind }, [[w, M[w] - 1n]], bs(le32(M[w] - 1n)));
  // A point: its compressed form, 32 bytes on the Edwards curves, 33 (not a Bytes<32>) on the others.
  for (const [type, q] of [['Point<Jubjub>', J], ['Point<Jubjub>', J2], ['Point<Jubjub>', ED_ID], ['Point<Curve25519>', C], ['Point<Curve25519>', C2], ['Point<Curve25519>', ED_ID]]) {
    zop(`${kind} ${type} ${show(q).slice(0, 30)}`, { kind }, [[type, q]], bs(compressEd(q)));
  }
  for (const [type, q] of [['Point<Secp256k1>', K], ['Point<Secp256k1>', K2], ['Point<Secp256k1>', ID], ['Point<Secp256r1>', R], ['Point<Secp256r1>', R2], ['Point<Secp256r1>', ID]]) {
    zop(`${kind} ${type} ${show(q).slice(0, 30)}`, { kind }, [[type, q]], kind === 'toBytes' ? bs(sec1(q)) : null);
  }
  zop(`${kind} Bool`, { kind }, [['Bool', true]], null);
  zop(`${kind} Byte`, { kind }, [['Byte', 1n]], null);
  zop(`${kind} bytes`, { kind }, [['Bytes<32>', b32]], null);
}
const ones64 = Uint8Array.from({ length: 64 }, () => 0xff);
zop('fromBytes native from 64 bytes (reduced)', { kind: 'fromBytes', type: N }, [['Bytes<64>', ones64]], ((1n << 512n) - 1n) % P);
zop('fromBytes Scalar<Secp256k1> from 40 bytes', { kind: 'fromBytes', type: 'Scalar<Secp256k1>' }, [['Bytes<40>', b40]], ff('Scalar<Secp256k1>', leInt(b40) % M['Scalar<Secp256k1>']));
zop('fromBytes Scalar<Jubjub> from 5 bytes', { kind: 'fromBytes', type: 'Scalar<Jubjub>' }, [['Bytes<5>', b5]], ff('Scalar<Jubjub>', leInt(b5)));
zop('fromBytes Bool', { kind: 'fromBytes', type: 'Bool' }, [['Bytes<5>', b5]], null);
zop('fromBytes Byte', { kind: 'fromBytes', type: 'Byte' }, [['Bytes<1>', bytes(1)]], null);
// A point from bytes: exactly the compressed form of a point of the type, nothing else.
const flipTop = (arr) => { const o = [...arr]; o[31] ^= 0x80; return o; };
const B_ = (arr) => [`Bytes<${arr.length}>`, Uint8Array.from(arr)];
for (const kind of ['fromBytes', 'fromBytes32']) {
  for (const [c, G] of [['Jubjub', J], ['Curve25519', C]]) {
    const type = `Point<${c}>`, p = T.ED[c].p, op = { kind, type };
    zop(`${kind} ${type}`, op, [B_(compressEd(G))], pt(type, G));
    zop(`${kind} ${type}, the other sign`, op, [B_(flipTop(compressEd(G)))], pt(type, { x: p - G.x, y: G.y }));
    zop(`${kind} ${type} identity`, op, [B_(compressEd(ED_ID))], pt(type, ED_ID));
    zop(`${kind} ${type} identity with the sign bit`, op, [B_(flipTop(compressEd(ED_ID)))], null);
    zop(`${kind} ${type} y = p + 1`, op, [B_(le32(p + 1n))], null);
    zop(`${kind} ${type} no point with this y`, op, [B_(le32(noY[c]))], null);
    for (const [name, q] of OUTSIDE[c].filter((_, i) => kind === 'fromBytes' || i < 2)) zop(`${kind} ${type} ${name}`, op, [B_(compressEd({ x: q[0], y: q[1] }))], null);
  }
  zop(`${kind} Point<Jubjub> from 31 bytes`, { kind, type: 'Point<Jubjub>' }, [B_(compressEd(J).slice(0, 31))], null);
  zop(`${kind} Point<Jubjub> from 33 bytes`, { kind, type: 'Point<Jubjub>' }, [B_([...compressEd(J), 0])], null);
  for (const [c, G] of [['Secp256k1', K], ['Secp256r1', R]]) {
    const type = `Point<${c}>`, pm = T.SW[c], op = { kind, type }, enc = sec1(G);
    const only = (v) => (kind === 'fromBytes' ? v : null);   // 33 bytes are not a Bytes<32>
    zop(`${kind} ${type}`, op, [B_(enc)], only(pt(type, G)));
    zop(`${kind} ${type}, the other parity`, op, [B_([enc[0] ^ 1, ...enc.slice(1)])], only(swV(c, [G.x, pm.p - G.y, false])));
    zop(`${kind} ${type} identity`, op, [B_(new Array(33).fill(0))], only(pt(type, ID)));
    zop(`${kind} ${type} tag 04`, op, [B_([4, ...enc.slice(1)])], null);
    zop(`${kind} ${type} tag 00 with an x`, op, [B_([0, ...enc.slice(1)])], null);
    zop(`${kind} ${type} x on no point`, op, [B_([2, ...be32(noX[c])])], null);
    zop(`${kind} ${type} x not reduced`, op, [B_([2 + Number(smallX[c][1] & 1n), ...be32(smallX[c][0] + pm.p)])], null);
    zop(`${kind} ${type} small x`, op, [B_(sec1({ x: smallX[c][0], y: smallX[c][1] }))], only(swV(c, [smallX[c][0], smallX[c][1], false])));
    zop(`${kind} ${type} from 32 bytes`, op, [B_(enc.slice(1))], null);
    zop(`${kind} ${type} from 34 bytes`, op, [B_([...enc, 0])], null);
    zop(`${kind} ${type} from 65 bytes (uncompressed)`, op, [B_([4, ...be32(G.x), ...be32(G.y)])], null);
  }
}
zop('fromBytes Bytes<5>', { kind: 'fromBytes', type: 'Bytes<5>' }, [['Bytes<5>', b5]], null);
zop('fromBytes of a native', { kind: 'fromBytes', type: N }, [[N, 1n]], null);
zop('fromBytes32 Base<Curve25519>', { kind: 'fromBytes32', type: 'Base<Curve25519>' }, [['Bytes<32>', ones64.slice(0, 32)]], ff('Base<Curve25519>', ((1n << 256n) - 1n) % M['Base<Curve25519>']));
zop('fromBytes32 native', { kind: 'fromBytes32', type: N }, [['Bytes<32>', b32]], leInt(b32) % P);
zop('fromBytes32 of 31 bytes', { kind: 'fromBytes32', type: N }, [['Bytes<31>', bytes(31)]], null);
for (const kind of ['reverseBytes', 'reverse']) {
  zop(`${kind} 40`, { kind }, [['Bytes<40>', b40]], bs([...b40].reverse()));
  zop(`${kind} native`, { kind }, [[N, 1n]], null);
}
zop('bytes32FromLowHigh', { kind: 'bytes32FromLowHigh' }, [[N, leInt(b32.slice(0, 31))], [N, BigInt(b32[31])]], bs(b32));
zop('bytes32FromLowHigh high too big', { kind: 'bytes32FromLowHigh' }, [[N, 0n], [N, 256n]], null);
zop('bytes32FromLowHigh low too big', { kind: 'bytes32FromLowHigh' }, [[N, 1n << 248n], [N, 0n]], null);
// Operands that are not native: read through their 32 bytes (`into_bytes32`), as the evaluator does.
const lowHigh = (lo, hi) => bs([...le32(lo).slice(0, 31), Number(hi)]);
zop('bytes32FromLowHigh of two Scalar<Jubjub>', { kind: 'bytes32FromLowHigh' }, [['Scalar<Jubjub>', 5n], ['Scalar<Jubjub>', 7n]], lowHigh(5n, 7n));
zop('bytes32FromLowHigh of a Base<Secp256k1> and a native', { kind: 'bytes32FromLowHigh' }, [['Base<Secp256k1>', (1n << 248n) - 1n], [N, 255n]], lowHigh((1n << 248n) - 1n, 255n));
zop('bytes32FromLowHigh, Base<Secp256k1> low too big', { kind: 'bytes32FromLowHigh' }, [['Base<Secp256k1>', 1n << 248n], [N, 0n]], null);
zop('bytes32FromLowHigh, Scalar<Secp256r1> high too big', { kind: 'bytes32FromLowHigh' }, [[N, 0n], ['Scalar<Secp256r1>', 256n]], null);
zop('bytes32FromLowHigh of two Jubjub identities', { kind: 'bytes32FromLowHigh' }, [['Point<Jubjub>', ED_ID], ['Point<Jubjub>', ED_ID]], lowHigh(1n, 1n));
zop('bytes32FromLowHigh of a Jubjub point', { kind: 'bytes32FromLowHigh' }, [['Point<Jubjub>', J], [N, 0n]], J.y < 1n << 248n && J.x % 2n === 0n ? lowHigh(J.y, 0n) : null);
zop('bytes32FromLowHigh of a Secp256k1 point', { kind: 'bytes32FromLowHigh' }, [['Point<Secp256k1>', ID], [N, 0n]], null);
zop('bytes32FromLowHigh of Bools', { kind: 'bytes32FromLowHigh' }, [['Bool', true], ['Bool', true]], null);
zop('bytes32FromLowHigh of a Byte', { kind: 'bytes32FromLowHigh' }, [['Byte', 1n], [N, 0n]], null);
zop('bytes32FromLowHigh of Bytes<32>', { kind: 'bytes32FromLowHigh' }, [['Bytes<32>', new Uint8Array(32)], [N, 0n]], null);
zop('slice across limbs', { kind: 'slice', start: 3, length: 30 }, [['Bytes<40>', b40]], bs(b40.slice(3, 33)));
zop('slice to the end', { kind: 'slice', start: 35, length: 5 }, [['Bytes<40>', b40]], bs(b40.slice(35)));
zop('slice of length 0', { kind: 'slice', start: 0, length: 0 }, [['Bytes<40>', b40]], null);
zop('slice past the end', { kind: 'slice', start: 36, length: 5 }, [['Bytes<40>', b40]], null);
zop('nth 35', { kind: 'nth', index: 35 }, [['Bytes<40>', b40]], { t: 'byte', v: b40[35] });
zop('nth past the end', { kind: 'nth', index: 40 }, [['Bytes<40>', b40]], null);
zop('concat', { kind: 'concat' }, [['Bytes<5>', b5], ['Byte', 9n], ['Bytes<32>', b32]], bs([...b5, 9, ...b32]));
zop('concat of one', { kind: 'concat' }, [['Bytes<5>', b5]], bs(b5));
zop('concat of nothing', { kind: 'concat' }, [], null);
zop('concat with a native', { kind: 'concat' }, [['Bytes<5>', b5], [N, 1n]], null);
{
  // The longest byte string has 2^24 bytes: a longer concatenation has no type.
  const half = { t: 'bytes', bs: new Array(T.MAX_BYTES_LEN / 2).fill(7) };
  const whole = T.evalZop({ kind: 'concat' }, [half, half]);
  report(whole !== null && whole.bs.length === 1 << 24, 'zop concat to 2^24 bytes');
  report(T.evalZop({ kind: 'concat' }, [half, half, { t: 'byte', v: 1 }]) === null, 'zop concat to 2^24 + 1 bytes: none');
  report(T.decodeVal(ty(`Bytes<${(1 << 24) + 1}>`), new Array(541202).fill(0n)) === null && T.decodeVal(ty(`Bytes<${1 << 24}>`), new Array(541201).fill(0n)) !== null,
    'Bytes<2^24> is a type, Bytes<2^24 + 1> is not');
}
// Booleans
for (const [kind, f] of [['boolAnd', (a, b) => a && b], ['boolOr', (a, b) => a || b], ['boolXor', (a, b) => a !== b]]) {
  for (const xs of [[true], [true, false], [true, true, false], [false, false, false]]) {
    zop(`${kind} ${xs}`, { kind }, xs.map((x) => ['Bool', x]), B(xs.slice(1).reduce(f, xs[0])));
  }
  zop(`${kind} of nothing`, { kind }, [], null);
  zop(`${kind} of a native`, { kind }, [['Bool', true], [N, 1n]], null);
}
// hashToCurve, fromCoords, jubjubScalarFromNative
const fieldVec = (n) => new rt.CompactTypeVector(n, rt.CompactTypeField);
zop('hashToCurve [1, 2, 3]', { kind: 'hashToCurve' }, [[N, 1n], [N, 2n], [N, 3n]], pt('Point<Jubjub>', rt.hashToCurve(fieldVec(3), [1n, 2n, 3n])));
zop('hashToCurve [p-1]', { kind: 'hashToCurve' }, [[N, P - 1n]], pt('Point<Jubjub>', rt.hashToCurve(rt.CompactTypeField, P - 1n)));
zop('hashToCurve []', { kind: 'hashToCurve' }, [], pt('Point<Jubjub>', rt.hashToCurve(fieldVec(0), [])));
zop('hashToCurve of a Bool', { kind: 'hashToCurve' }, [['Bool', true]], null);
zop('fromCoords Jubjub', { kind: 'fromCoords' }, [[N, J.x], [N, J.y]], pt('Point<Jubjub>', J));
zop('fromCoords Jubjub off the curve', { kind: 'fromCoords' }, [[N, J.x], [N, J.x]], null);
zop('fromCoords Jubjub identity', { kind: 'fromCoords' }, [[N, 0n], [N, 1n]], pt('Point<Jubjub>', ED_ID));
zop('fromCoords Curve25519 identity', { kind: 'fromCoords' }, [['Base<Curve25519>', 0n], ['Base<Curve25519>', 1n]], pt('Point<Curve25519>', ED_ID));
// On the curve, outside the prime-order subgroup: not a point of the type.
for (const [name, q] of OUTSIDE.Jubjub) zop(`fromCoords Jubjub ${name}`, { kind: 'fromCoords' }, [[N, q[0]], [N, q[1]]], null);
for (const [name, q] of OUTSIDE.Curve25519) zop(`fromCoords Curve25519 ${name}`, { kind: 'fromCoords' }, [['Base<Curve25519>', q[0]], ['Base<Curve25519>', q[1]]], null);
for (const c of ['Jubjub', 'Curve25519']) {
  for (const [name, q] of OUTSIDE[c].slice(0, 8)) zop(`loadConstant Point<${c}> ${name}`, { kind: 'loadConstant', type: `Point<${c}>`, encoding: T.encodeVal(edPt(c, q)).map(String) }, [], null);
}
for (const [c, Q] of [['Secp256k1', K], ['Secp256r1', R], ['Curve25519', C]]) {
  zop(`fromCoords ${c}`, { kind: 'fromCoords' }, [[`Base<${c}>`, Q.x], [`Base<${c}>`, Q.y]], pt(`Point<${c}>`, { ...Q }));
  zop(`fromCoords ${c} off the curve`, { kind: 'fromCoords' }, [[`Base<${c}>`, Q.x], [`Base<${c}>`, Q.y + 1n]], null);
  zop(`fromCoords ${c} scalars`, { kind: 'fromCoords' }, [[`Scalar<${c}>`, 1n], [`Scalar<${c}>`, 1n]], null);
}
zop('fromCoords Secp256k1 (0, 0) is not the identity', { kind: 'fromCoords' }, [['Base<Secp256k1>', 0n], ['Base<Secp256k1>', 0n]], null);
zop('fromCoords mixed', { kind: 'fromCoords' }, [[N, 1n], ['Base<Curve25519>', 1n]], null);
zop('jubjubScalarFromNative p-1', { kind: 'jubjubScalarFromNative' }, [[N, P - 1n]], ff('Scalar<Jubjub>', (P - 1n) % M['Scalar<Jubjub>']));
zop('jubjubScalarFromNative Bool', { kind: 'jubjubScalarFromNative' }, [['Bool', true]], null);
// UnpackOp
for (const type of TYPES16) {
  const js = SAMPLES[type]?.at(-1) ?? bytes(ty(type).n);
  unpack(`encode ${type}`, 'encode', [type, js], T.encodeVal(V(type, js)));
}
unpack('bytesIntoNatives 40', 'bytesIntoNatives', ['Bytes<40>', b40], [leInt(b40.slice(0, 31)), leInt(b40.slice(31))]);
unpack('bytesIntoNatives 5', 'bytesIntoNatives', ['Bytes<5>', b5], [leInt(b5)]);
unpack('bytesIntoNatives of a native', 'bytesIntoNatives', [N, 1n], null);
unpack('bytes32IntoLowHigh', 'bytes32IntoLowHigh', ['Bytes<32>', b32], [leInt(b32.slice(0, 31)), BigInt(b32[31])]);
unpack('bytes32IntoLowHigh of 31 bytes', 'bytes32IntoLowHigh', ['Bytes<31>', bytes(31)], null);
unpack('intoCoords Jubjub', 'intoCoords', ['Point<Jubjub>', J], [J.x, J.y]);
for (const [c, Q] of [['Secp256k1', K], ['Secp256r1', R], ['Curve25519', C]]) {
  unpack(`intoCoords ${c}`, 'intoCoords', [`Point<${c}>`, Q], [ff(`Base<${c}>`, Q.x), ff(`Base<${c}>`, Q.y)]);
}
unpack('intoCoords Secp256k1 identity', 'intoCoords', ['Point<Secp256k1>', ID], null);
unpack('intoCoords Curve25519 identity', 'intoCoords', ['Point<Curve25519>', ED_ID], [ff('Base<Curve25519>', 0n), ff('Base<Curve25519>', 1n)]);
unpack('intoCoords of a scalar', 'intoCoords', ['Scalar<Jubjub>', 1n], null);

// Run every case through the executor's evaluator.
const opsSeen = new Set(), unpacksSeen = new Set();
for (const c of cases) {
  const vs = c.args.map(([type, js]) => V(type, js));
  if (c.op) {
    opsSeen.add(c.op.kind);
    c.mine = T.evalZop(c.op, vs);
    report(eqVals(c.mine, c.expect), `zop ${c.name}`, `executor ${show(c.mine)} expected ${show(c.expect)}`);
  } else {
    unpacksSeen.add(c.unpack);
    c.mine = T.evalUnpack(c.unpack, vs[0]);
    report(eqList(c.mine, c.expect), `unpack ${c.name}`, `executor ${show(c.mine)} expected ${show(c.expect)}`);
  }
}
const ALL_ZOPS = ['copy', 'loadConstant', 'condSelect', 'testEq', 'add', 'mul', 'neg', 'inv', 'not', 'reconstituteField', 'byteHash',
  'bytesFromNatives', 'toBytes', 'intoBytes32', 'fromBytes', 'fromBytes32', 'reverseBytes', 'reverse', 'bytes32FromLowHigh', 'slice',
  'nth', 'concat', 'boolAnd', 'boolOr', 'boolXor', 'ecMul', 'ecMulGen', 'hashToCurve', 'fromCoords', 'jubjubScalarFromNative'];
report(ALL_ZOPS.every((k) => opsSeen.has(k)), `every zop has cases (${opsSeen.size})`, ALL_ZOPS.filter((k) => !opsSeen.has(k)).join(' '));
report(unpacksSeen.size === 4, 'every unpack op has cases');

// ---------------------------------------------------------------- 3. the real checker

const ZKIR_OP = {
  copy: (o, a) => ({ op: 'copy', output: o, val: a[0] }),
  condSelect: (o, a) => ({ op: 'cond_select', output: o, bit: a[0], a: a[1], b: a[2] }),
  testEq: (o, a) => ({ op: 'test_eq', output: o, a: a[0], b: a[1] }),
  add: (o, a) => ({ op: 'add', output: o, a: a[0], b: a[1] }),
  mul: (o, a) => ({ op: 'mul', output: o, a: a[0], b: a[1] }),
  neg: (o, a) => ({ op: 'neg', output: o, a: a[0] }),
  inv: (o, a) => ({ op: 'inv', output: o, a: a[0] }),
  not: (o, a) => ({ op: 'not', output: o, a: a[0] }),
  reconstituteField: (o, a, op) => ({ op: 'reconstitute_field', output: o, divisor: a[0], modulus: a[1], bits: op.bits }),
  byteHash: (o, a, op) => ({ op: op.hash === 'persistent' ? 'persistent_hash' : op.hash, output: o, alignment: op.align.map(atom), inputs: a }),
  bytesFromNatives: (o, a, op) => ({ op: 'bytes_from_natives', output: o, inputs: a, len: op.length }),
  toBytes: (o, a) => ({ op: 'to_bytes', output: o, input: a[0] }),
  intoBytes32: (o, a) => ({ op: 'into_bytes32', output: o, input: a[0] }),
  fromBytes: (o, a, op) => ({ op: 'from_bytes', type: op.type, output: o, bytes: a[0] }),
  fromBytes32: (o, a, op) => ({ op: 'from_bytes32', type: op.type, output: o, bytes: a[0] }),
  reverseBytes: (o, a) => ({ op: 'reverse_bytes', output: o, bytes: a[0] }),
  reverse: (o, a) => ({ op: 'reverse', output: o, bytes: a[0] }),
  bytes32FromLowHigh: (o, a) => ({ op: 'bytes32_from_low_high', output: o, inputs: [a[0], a[1]] }),
  slice: (o, a, op) => ({ op: 'slice', output: o, bytes: a[0], start: op.start, len: op.length }),
  nth: (o, a, op) => ({ op: 'nth', output: o, bytes: a[0], index: op.index }),
  concat: (o, a) => ({ op: 'concat', output: o, inputs: a }),
  boolAnd: (o, a) => ({ op: 'and', output: o, inputs: a }),
  boolOr: (o, a) => ({ op: 'or', output: o, inputs: a }),
  boolXor: (o, a) => ({ op: 'xor', output: o, inputs: a }),
  ecMul: (o, a) => ({ op: 'ec_mul', output: o, a: a[0], scalar: a[1] }),
  ecMulGen: (o, a) => ({ op: 'ec_mul_generator', output: o, scalar: a[0] }),
  hashToCurve: (o, a) => ({ op: 'hash_to_curve', output: o, inputs: a }),
  fromCoords: (o, a) => ({ op: 'from_coordinates', output: o, inputs: [a[0], a[1]] }),
  jubjubScalarFromNative: (o, a) => ({ op: 'jubjub_scalar_from_native', output: o, native: a[0] }),
  loadConstant: (o, _a, op) => ({ op: 'load_constant', type: op.type, encoding: op.encoding.map(imm), output: o }),
};
const ZKIR_UNPACK = {
  encode: (os, a) => ({ op: 'encode', input: a, outputs: os }),
  bytesIntoNatives: (os, a) => ({ op: 'bytes_into_natives', outputs: os, bytes: a }),
  bytes32IntoLowHigh: (os, a) => ({ op: 'bytes32_into_low_high', outputs: os, bytes: a }),
  intoCoords: (os, a) => ({ op: 'into_coordinates', outputs: os, point: a }),
};

let reg = 100;
const fresh = (h) => `%${h}.${reg++}`;
/** Instructions constraining register `r` to the value `v` (its encoding, if not native); `bump` changes one element. */
function constrainTo(r, v, bump) {
  const fs = typeof v === 'bigint' ? null : T.encodeVal(v);
  if (fs === null) return [{ op: 'constrain_eq', a: r, b: imm(v + (bump ? 1n : 0n)) }];
  const outs = fs.map(() => fresh('e'));
  return [{ op: 'encode', input: r, outputs: outs }, ...outs.map((o, i) => ({ op: 'constrain_eq', a: o, b: imm(fs[i] + (bump && i === 0 ? 1n : 0n)) }))];
}

const jobs = [];
for (const c of cases.filter((c) => !c.noZkir)) {
  reg = 100;
  const inputs = c.args.map(([type], i) => ({ name: `%a.${i}`, type }));
  const preInputs = c.args.flatMap(([type, js]) => T.encodeVal(V(type, js)));
  const names = inputs.map((i) => i.name);
  const result = c.mine;
  let body, outRegs;
  if (c.op) {
    const out = fresh('r');
    body = [ZKIR_OP[c.op.kind](out, names, c.op)];
    outRegs = [out];
  } else {
    const n = result === null ? (c.unpack === 'intoCoords' || c.unpack === 'bytes32IntoLowHigh' ? 2 : 1) : result.length;
    outRegs = Array.from({ length: n }, () => fresh('r'));
    body = [ZKIR_UNPACK[c.unpack](outRegs, names[0])];
  }
  const vals = result === null ? null : c.op ? [result] : result;
  const circuit = (bump) => ({
    inputs, instructions: [...body, ...(vals ? vals.flatMap((v, i) => constrainTo(outRegs[i], v, bump && i === 0)) : []), { op: 'output', vals: [] }],
    pre: { inputs: preInputs },
  });
  if (vals) {
    jobs.push({ c, want: true, label: 'accepts the executor\'s value', z: circuit(false) });
    jobs.push({ c, want: false, label: 'rejects another value', z: circuit(true) });
  } else {
    jobs.push({ c, want: false, label: 'rejects (the executor does)', z: circuit(false) });
  }
}
// `constrain_eq` (the `constrainEq` statement): holds of two equal values of one type, and of nothing else.
for (const [ta, a, tb, b] of [[N, 3n, N, 3n], [N, 3n, N, 4n], ['Bool', true, 'Bool', true], ['Bool', true, 'Bool', false], ['Byte', 7n, 'Byte', 7n],
  ['Bytes<40>', bytes(40), 'Bytes<40>', bytes(40)], ['Bytes<40>', bytes(40), 'Bytes<40>', bytes(40, 2)], ['Bytes<1>', Uint8Array.from([7]), 'Bytes<2>', Uint8Array.from([7, 0])],
  ['Byte', 7n, 'Bytes<1>', Uint8Array.from([7])], ['Bool', true, N, 1n], ['Point<Jubjub>', J, 'Point<Jubjub>', J], ['Point<Jubjub>', J, 'Point<Jubjub>', J2],
  ['Point<Jubjub>', ED_ID, 'Point<Curve25519>', ED_ID], ['Point<Secp256k1>', ID, 'Point<Secp256k1>', ID], ['Point<Secp256k1>', ID, 'Point<Secp256r1>', ID],
  ['Scalar<Jubjub>', 5n, 'Scalar<Jubjub>', 5n], ['Scalar<Jubjub>', 5n, N, 5n], ['Base<Secp256k1>', 5n, 'Scalar<Secp256k1>', 5n], ['Base<Curve25519>', 5n, 'Base<Curve25519>', 6n]]) {
  const va = V(ta, a), vb = V(tb, b), same = T.valEq(va, vb);
  jobs.push({ c: { name: `constrain_eq ${ta} ${show(a).slice(0, 20)}, ${tb} ${show(b).slice(0, 20)}` }, want: same, label: same ? 'holds' : 'fails',
    z: { inputs: [{ name: '%a.0', type: ta }, { name: '%b.1', type: tb }], instructions: [{ op: 'constrain_eq', a: '%a.0', b: '%b.1' }, { op: 'output', vals: [] }], pre: { inputs: [...T.encodeVal(va), ...T.encodeVal(vb)] } } });
}
// Instructions that take native operands only, given a register of another type; and what an
// `impact` whose guard is 0 does not look at.
{
  const on = (name, type, xs, ins, want, extra = {}) => jobs.push({ c: { name }, want, label: want ? 'accepts' : 'rejects',
    z: { inputs: [{ name: '%a.0', type }], outputs: extra.outputs, instructions: [...ins, { op: 'output', vals: extra.vals ?? [] }], pre: { inputs: xs, ...extra.pre } } });
  for (const [type, xs] of [['Bool', [1n]], ['Byte', [1n]], ['Scalar<Jubjub>', [1n]], ['Bytes<1>', [1n]]]) {
    on(`assert of a ${type}`, type, xs, [{ op: 'assert', cond: '%a.0' }], false);
    on(`constrain_to_boolean of a ${type}`, type, xs, [{ op: 'constrain_to_boolean', val: '%a.0' }], false);
    on(`constrain_bits of a ${type}`, type, xs, [{ op: 'constrain_bits', val: '%a.0', bits: 8 }], false);
    on(`less_than of a ${type}`, type, xs, [{ op: 'less_than', output: '%r.1', a: '%a.0', b: '%a.0', bits: 8 }], false);
    on(`div_mod_power_of_two of a ${type}`, type, xs, [{ op: 'div_mod_power_of_two', outputs: ['%q.1', '%r.2'], val: '%a.0', bits: 8 }], false);
    on(`transient_hash of a ${type}`, type, xs, [{ op: 'transient_hash', output: '%r.1', inputs: ['%a.0'] }], false);
    on(`cond_select on a ${type} bit`, type, xs, [{ op: 'cond_select', output: '%r.1', bit: '%a.0', a: imm(1n), b: imm(2n) }], false);
    on(`private_input guarded by a ${type}`, type, xs, [{ op: 'private_input', type: N, output: '%r.1', guard: '%a.0' }], false, { pre: { priv: [0n] } });
    on(`impact guarded by a ${type}`, type, xs, [{ op: 'impact', guard: '%a.0', inputs: [] }], false);
    on(`impact of a ${type}, guard 1`, type, xs, [{ op: 'impact', guard: imm(1n), inputs: ['%a.0'] }], false, { pre: { ptIn: xs } });
    on(`impact of a ${type}, guard 0 (not looked at)`, type, xs, [{ op: 'impact', guard: imm(0n), inputs: ['%a.0'] }], true);
    on(`output of a ${type} as its type`, type, xs, [], true, { outputs: [type], vals: ['%a.0'] });
    on(`output of a ${type} as a native`, type, xs, [], false, { outputs: [N], vals: ['%a.0'] });
  }
  on('output of a Bytes<2> as a Bytes<3>', 'Bytes<2>', [1n], [], false, { outputs: ['Bytes<3>'], vals: ['%a.0'] });
  on('output of a native as a Bool', N, [1n], [], false, { outputs: ['Bool'], vals: ['%a.0'] });
  // The longest Bytes<N> type, and one byte more (which is no type).
  for (const [n, want] of [[1 << 24, true], [(1 << 24) + 1, false]]) {
    jobs.push({ c: { name: `private_input Bytes<${n}>, guard 0` }, want, label: want ? 'the default value' : 'no such type',
      z: { inputs: [], instructions: [{ op: 'private_input', type: `Bytes<${n}>`, output: '%v.0', guard: imm(0n) }, { op: 'output', vals: [] }], pre: { inputs: [] } } });
  }
}
// Decoding: wherever a typed value is made from field elements (a circuit input, `private_input`,
// `public_input`, `load_constant`), the checker must accept exactly the encodings `decodeVal`
// accepts, as the same value.
const DECODE = {
  'an input': (type, xs) => ({ inputs: [{ name: '%v.0', type }], body: [], pre: { inputs: xs } }),
  private_input: (type, xs) => ({ inputs: [], body: [{ op: 'private_input', type, output: '%v.0', guard: null }], pre: { inputs: [], priv: xs } }),
  public_input: (type, xs) => ({ inputs: [], body: [{ op: 'public_input', type, output: '%v.0', guard: null }], pre: { inputs: [], ptOut: xs } }),
  load_constant: (type, xs) => ({ inputs: [], body: [{ op: 'load_constant', type, encoding: xs.map(imm), output: '%v.0' }], pre: { inputs: [] } }),
};
const decodeJob = (how, type, xs, then = []) => {
  const d = DECODE[how](type, xs);
  return { inputs: d.inputs, instructions: [...d.body, ...then, { op: 'output', vals: [] }], pre: d.pre };
};
for (const [type, xs] of undecodable.filter(([type]) => type !== 'Bytes<0>')) {
  for (const how of Object.keys(DECODE)) {
    jobs.push({ c: { name: `${how}, ${type} [${xs}]`.slice(0, 150) }, want: false, label: 'rejects what does not decode', z: decodeJob(how, type, xs) });
  }
}
for (const [type, samples] of Object.entries(SAMPLES)) {
  for (const js of samples) {
    const v = V(type, js), fs = T.encodeVal(v);
    for (const how of Object.keys(DECODE)) {
      reg = 100;
      const name = `${how}, ${type} ${show(js)}`.slice(0, 150);
      jobs.push({ c: { name }, want: true, label: 'decodes to the value', z: decodeJob(how, type, fs, constrainTo('%v.0', v, false)) });
      jobs.push({ c: { name }, want: false, label: 'not to another', z: decodeJob(how, type, fs, constrainTo('%v.0', v, true)) });
    }
  }
}
// A `private_input` or `public_input` whose guard is 0 reads nothing and gives the default value.
for (const type of Object.keys(SAMPLES)) {
  for (const op of ['private_input', 'public_input']) {
    reg = 100;
    jobs.push({ c: { name: `${op} ${type}, guard 0` }, want: true, label: 'the default value',
      z: { inputs: [], instructions: [{ op, type, output: '%v.0', guard: imm(0n) }, ...constrainTo('%v.0', T.defaultVal(ty(type)), false), { op: 'output', vals: [] }], pre: { inputs: [] } } });
  }
}
// A typed Bytes<N> read from the ledger: `public_input`, `encode`, and an `impact` declaring the
// `popeq` with the elements read. The transcript the runtime derives from the cell the executor
// writes (`alignedOfTyped`: one atom per element) is what the circuit reads. The same bytes in a
// native Bytes<N> cell (one atom) have their elements in the opposite order over 31 bytes: they
// do not decode, or decode to other bytes.
for (const n of [20, 31, 32, 40, 62, 64]) {
  const type = `Bytes<${n}>`, t = ty(type), b = bytes(n, 5), v = V(type, b);
  const read = (aligned) => {
    reg = 100;
    const fs = fieldsOf(aligned), outs = fs.map(() => fresh('f'));
    const declared = [0x0cn, BigInt(aligned.alignment.length), ...aligned.alignment.map((a) => BigInt(a.value.length))];
    return {
      inputs: [{ name: '%w.1', type }],
      instructions: [
        { op: 'public_input', type, output: '%v.0', guard: null }, { op: 'encode', input: '%v.0', outputs: outs },
        { op: 'impact', guard: imm(1n), inputs: [...declared.map(imm), ...outs] }, { op: 'constrain_eq', a: '%v.0', b: '%w.1' }, { op: 'output', vals: [] },
      ],
      pre: { inputs: T.encodeVal(v), ptOut: fs, ptIn: [...declared, ...fs] },
    };
  };
  const d = new rt.CompactTypeBytes(n);
  jobs.push({ c: { name: `ledger read of a typed ${type}` }, want: true, label: 'reads the bytes written', z: read(T.alignedOfTyped(t, v)) });
  jobs.push({ c: { name: `typed read of a native ${type} cell` }, want: n <= 31, label: n <= 31 ? 'the same cell' : 'not the bytes written',
    z: read({ value: d.toValue(b), alignment: d.alignment() }) });
}
// The longest byte string: 64 bytes doubled 18 times is 2^24 bytes; one more byte is too many.
{
  const doubled = (k) => [{ op: 'sha512', output: '%h.0', alignment: [], inputs: [] },
    ...Array.from({ length: k }, (_, i) => ({ op: 'concat', output: `%h.${i + 1}`, inputs: [`%h.${i}`, `%h.${i}`] }))];
  jobs.push({ c: { name: 'concat to 2^24 bytes' }, want: true, label: 'accepts',
    z: { inputs: [], instructions: [...doubled(18), { op: 'output', vals: [] }], pre: { inputs: [] } } });
  jobs.push({ c: { name: 'concat to 2^24 + 1 bytes' }, want: false, label: 'rejects',
    z: { inputs: [], instructions: [...doubled(18), { op: 'nth', output: '%b.90', bytes: '%h.0', index: 0 }, { op: 'concat', output: '%big.91', inputs: ['%h.18', '%b.90'] }, { op: 'output', vals: [] }], pre: { inputs: [] } } });
}

const results = checkAll(jobs.map((j) => j.z));
jobs.forEach((j, i) => {
  const r = results[i];
  report(r.ok === j.want, `zkir check: ${j.c.name}: ${j.label}`, r.ok ? 'accepted' : `rejected: ${r.error}`);
});
console.log(`${jobs.length} circuits through the real checker`);
if (process.env.TYPED_VECTORS) {
  writeVectors(process.env.TYPED_VECTORS, jobs.map((j) => j.z), results, jobs.map((j) => `${j.c.name}: ${j.label}`));
  console.log(`${jobs.length} vectors written to ${process.env.TYPED_VECTORS}`);
}
done('typed-ops');
