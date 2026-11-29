// Writes the typed-IR contract.json fixtures (format damp-contract/5 with the
// typed additions; see the export schema in docs and Damp/Compile/Export.lean).
// The Lean pipeline cannot produce typed circuits yet, so these are written by
// hand, as the exporter would write them:
//
//   e2e_ec_arith/contract.json         the circuits of e2e_ec_arith.compact (all
//                                      but jHashToCurveStruct, whose compactc
//                                      ZKIR zkir-v3 itself rejects), statement
//                                      for statement what compactc's ZKIR does
//   e2e_secp256k1_ecdsa/contract.json  setKey and ethAddress of
//                                      e2e_secp256k1_ecdsa.compact
//   misc/contract.json                 everything else: typed ledger reads
//                                      (a Bytes<N> of two elements too),
//                                      typed witnesses, every unpack op, Bool,
//                                      Byte and Bytes<N> values, typed values
//                                      inside structs and vectors, failures
//
// The compactc output of the two probes (contract/index.js, zkir/) is copied
// from the probe directory of the typed-surface reference.
//
// Usage: node fixtures/typed/make.mjs

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));

const v = (n) => ({ kind: 'var', var: n });
const c = (x) => ({ kind: 'const', value: String(x) });
const z = (kind, args, extra = {}) => ({ kind: 'zop', op: { kind, ...extra }, args });
const prim = (type) => ({ kind: 'zkir', type });
const F = { kind: 'field' };
const B = (length) => ({ kind: 'bytes', length });
const ALIGN = {
  'Point<Jubjub>': [F, F], 'Scalar<Jubjub>': [F],
  'Point<Secp256k1>': [B(24), B(8), B(24), B(8), F], 'Point<Secp256r1>': [B(24), B(8), B(24), B(8), F],
  'Point<Curve25519>': [B(24), B(8), B(24), B(8)],
  'Base<Secp256k1>': [B(24), B(8)], 'Base<Secp256r1>': [B(24), B(8)], 'Base<Curve25519>': [B(24), B(8)],
  'Scalar<Secp256k1>': [B(24), B(8)], 'Scalar<Secp256r1>': [B(24), B(8)], 'Scalar<Curve25519>': [B(26), B(7)],
  // A typed Bytes<N>: one atom per element of its encoding, 31 bytes each and the rest (`zkirEncodedAlign`).
  Bool: [B(1)], Byte: [B(1)], 'Bytes<20>': [B(20)], 'Bytes<40>': [B(31), B(9)], Field: [F],
};
const key = (slot) => ({ align: [B(1)], vals: [c(slot)] });
const writeCell = (slot, align, vals) => [
  { kind: 'push', storage: false, value: key(slot) },
  { kind: 'push', storage: true, value: { align, vals } },
  { kind: 'ins', cached: false, n: 1 },
];
const readCell = (slot, align, vars) => [
  { kind: 'dup', n: 0 },
  { kind: 'idx', cached: false, pushPath: false, path: [key(slot)] },
  { kind: 'popeq', cached: false, align, result: vars.map(v) },
];
const ledger = (guard, reads, ops) => ({ kind: 'ledger', guard, reads, ops });
const ledgerTyped = (guard, reads, ops) => ({ kind: 'ledgerTyped', guard, reads, ops });
const bindVal = (n, expr, hint = 't') => ({ kind: 'bindVal', var: n, hint, expr });
const unpack = (op, input, outs) => ({ kind: 'unpack', op, input, outs });
const input = (n, type) => (type === 'Field' ? n : { var: n, type });
const output = (expr, type) => (type === 'Field' ? expr : { expr, type });
const shapeOf = (type) => (type === 'Field' ? F : prim(type));
const unit = { kind: 'tuple', elems: [] };

// ---------------------------------------------------------------- e2e_ec_arith

/**
 * A circuit of e2e_ec_arith: arguments `args` ([name, type]), a body computing
 * the result into variable `r` (statements from `body(next)`, `next()` a fresh
 * variable), then the result stored in ledger slot `slot` and returned.
 */
function arith(name, args, slot, type, body) {
  // Every argument is one variable, except a Bytes<32>, which is two native limbs.
  let n = 0;
  const inputs = [];
  for (const [, t] of args) {
    if (t === 'Bytes<32>') inputs.push(n++, n++);
    else inputs.push(input(n++, t));
  }
  const next = () => n++;
  const stmts = [];
  const r = body(stmts, next);
  if (type === 'Field') stmts.push(ledger(c(1), [], writeCell(slot, [F], [v(r)])));
  else {
    const enc = ALIGN[type].map(() => next());
    stmts.push(unpack('encode', v(r), enc));
    stmts.push(ledger(c(1), [], writeCell(slot, ALIGN[type], enc.map(v))));
  }
  return {
    name, proof: true,
    args: args.map(([a, t]) => ({ name: a, shape: t === 'Bytes<32>' ? B(32) : shapeOf(t) })),
    inputs,
    body: stmts, result: shapeOf(type), outputs: [output(v(r), type)],
  };
}
const op1 = (kind, extra) => (s, next) => { const r = next(); s.push(bindVal(r, z(kind, [v(0)], extra))); return r; };
const op2 = (kind) => (s, next) => { const r = next(); s.push(bindVal(r, z(kind, [v(0), v(1)]))); return r; };
const coord = (i) => (s, next) => { const x = next(), y = next(); s.push(unpack('intoCoords', v(0), [x, y])); return i === 0 ? x : y; };

const ecArith = {
  name: 'e2e_ec_arith', format: 'damp-contract/5', constructor: null,
  ledger: [['jp', 'Point<Jubjub>'], ['kp', 'Point<Secp256k1>'], ['rp', 'Point<Secp256r1>'], ['cp', 'Point<Curve25519>'],
    ['f', 'Field'], ['kb', 'Base<Secp256k1>'], ['rb', 'Base<Secp256r1>'], ['cb', 'Base<Curve25519>']]
    .map(([name, t], index) => ({ name, index, type: { kind: 'cell', shape: shapeOf(t) } })),
  circuits: [],
};
const J = 'Point<Jubjub>', JS = 'Scalar<Jubjub>';
ecArith.circuits.push(
  arith('jAdd', [['a', J], ['b', J]], 0, J, op2('add')),
  arith('jMul', [['a', J], ['s', JS]], 0, J, op2('ecMul')),
  arith('jMulGen', [['s', JS]], 0, J, op1('ecMulGen')),
  arith('jNeg', [['a', J]], 0, J, op1('neg')),
  arith('jX', [['a', J]], 4, 'Field', coord(0)),
  arith('jY', [['a', J]], 4, 'Field', coord(1)),
  arith('jConstruct', [['x', 'Field'], ['y', 'Field']], 0, J, op2('fromCoords')),
  arith('jMulField', [['a', J], ['s', 'Field']], 0, J, (s, next) => {
    const r = next();
    s.push(bindVal(r, z('ecMul', [v(0), z('jubjubScalarFromNative', [v(1)])])));
    return r;
  }),
  arith('jCombo', [['a', J], ['b', J], ['s', JS], ['t', JS]], 0, J, (s, next) => {
    const r = next();
    s.push(bindVal(r, z('add', [z('ecMul', [v(0), v(2)]), z('add', [z('ecMulGen', [v(3)]), z('neg', [v(1)])])])));
    return r;
  }),
);
// jHashToCurve(x: Bytes<32>): two native limbs, range-checked as compactc does.
{
  const h = arith('jHashToCurve', [['x', 'Bytes<32>']], 0, J, (s, next) => {
    s.push({ kind: 'constrain', expr: v(0), range: { kind: 'bits', n: 8 } });
    s.push({ kind: 'constrain', expr: v(1), range: { kind: 'bits', n: 248 } });
    const r = next();
    s.push(bindVal(r, z('hashToCurve', [v(0), v(1)])));
    return r;
  });
  ecArith.circuits.push(h);
}
for (const [p, curve, pslot, bslot] of [['k', 'Secp256k1', 1, 5], ['r', 'Secp256r1', 2, 6], ['c', 'Curve25519', 3, 7]]) {
  const P = `Point<${curve}>`, S = `Scalar<${curve}>`, Bt = `Base<${curve}>`;
  ecArith.circuits.push(
    arith(`${p}Add`, [['a', P], ['b', P]], pslot, P, op2('add')),
    arith(`${p}Mul`, [['a', P], ['s', S]], pslot, P, op2('ecMul')),
    arith(`${p}MulGen`, [['s', S]], pslot, P, op1('ecMulGen')),
    arith(`${p}X`, [['a', P]], bslot, Bt, coord(0)),
    arith(`${p}Y`, [['a', P]], bslot, Bt, coord(1)),
  );
}

// ---------------------------------------------------------------- e2e_secp256k1_ecdsa (setKey, ethAddress)

const K = 'Point<Secp256k1>';
const secp = {
  name: 'e2e_secp256k1_ecdsa', format: 'damp-contract/5', constructor: null,
  ledger: [
    { name: 'pk', index: 0, type: { kind: 'cell', shape: prim(K) } },
    { name: 'ok', index: 1, type: { kind: 'cell', shape: { kind: 'bool' } } },
    { name: 'addr', index: 2, type: { kind: 'cell', shape: B(20) } },
  ],
  circuits: [
    {
      name: 'setKey', proof: true, args: [{ name: 'key', shape: prim(K) }], inputs: [{ var: 0, type: K }],
      body: [unpack('encode', v(0), [1, 2, 3, 4, 5]), ledger(c(1), [], writeCell(0, ALIGN[K], [1, 2, 3, 4, 5].map(v)))],
      result: unit, outputs: [],
    },
    {
      // The address: the last 20 bytes of keccak256 of x and y, 32 bytes each, big-endian.
      name: 'ethAddress', proof: true, args: [{ name: 'key', shape: prim(K) }], inputs: [{ var: 0, type: K }],
      body: [
        bindVal(1, z('testEq', [v(0), z('ecMulGen', [z('fromBytes', [z('toBytes', [c(0)])], { type: 'Scalar<Secp256k1>' })])])),
        { kind: 'assert', cond: z('not', [v(1)]), msg: 'the identity has no address' },
        unpack('intoCoords', v(0), [2, 3]),
        bindVal(4, z('concat', [z('reverse', [z('toBytes', [v(2)])]), z('reverse', [z('toBytes', [v(3)])])])),
        unpack('bytesIntoNatives', v(4), [5, 6, 7]),
        // bytes_into_natives puts the least significant limb first, the hash alignment the most significant
        bindVal(8, z('byteHash', [v(7), v(6), v(5)], { hash: 'keccak256', align: [B(64)] }), 'bytes'),
        bindVal(9, z('slice', [v(8)], { start: 12, length: 20 })),
        unpack('bytesIntoNatives', v(9), [10]),
        ledger(c(1), [], writeCell(2, [B(20)], [v(10)])),
      ],
      result: B(20), outputs: [{ expr: v(9), type: 'Bytes<20>' }],
    },
  ],
};

// ---------------------------------------------------------------- misc

const T4 = [K, 'Bytes<20>', 'Bool', JS];
const BLOB = 'Bytes<40>';
const tuple = (types) => ({ kind: 'tuple', elems: types.map(shapeOf) });
const misc = {
  name: 'typed_misc', format: 'damp-contract/5', constructor: null,
  ledger: [...T4, BLOB].map((t, index) => ({ name: ['pk', 'tag', 'flag', 'js', 'blob'][index], index, type: { kind: 'cell', shape: prim(t) } })),
  circuits: [],
};
// setAll(p, t, b, s): every typed value written, through `encode`.
{
  const body = [];
  let n = 4;
  const ops = [];
  T4.forEach((t, i) => {
    const enc = ALIGN[t].map(() => n++);
    body.push(unpack('encode', v(i), enc));
    ops.push(...writeCell(i, ALIGN[t], enc.map(v)));
  });
  body.push(ledger(c(1), [], ops));
  misc.circuits.push({
    name: 'setAll', proof: true, args: T4.map((t, i) => ({ name: `a${i}`, shape: prim(t) })), inputs: T4.map((t, i) => ({ var: i, type: t })),
    body, result: unit, outputs: [],
  });
}
// getAll(): every typed value read in one typed ledger statement.
{
  let n = 10;
  const reads = [], ops = [];
  T4.forEach((t, i) => {
    const enc = ALIGN[t].map(() => n++);
    reads.push({ var: i, type: t, enc });
    ops.push(...readCell(i, ALIGN[t], enc));
  });
  misc.circuits.push({
    name: 'getAll', proof: true, args: [], inputs: [], body: [ledgerTyped(c(1), reads, ops)],
    result: tuple(T4), outputs: T4.map((t, i) => output(v(i), t)),
  });
}
// setBlob(b), getBlob(): a typed Bytes<40>, more than one field element, written to a cell and read
// back in a typed ledger statement. Its two elements are aligned one atom each, in the order of its encoding.
misc.circuits.push(
  {
    name: 'setBlob', proof: true, args: [{ name: 'b', shape: prim(BLOB) }], inputs: [{ var: 0, type: BLOB }],
    body: [unpack('encode', v(0), [1, 2]), ledger(c(1), [], writeCell(4, ALIGN[BLOB], [1, 2].map(v)))],
    result: unit, outputs: [],
  },
  {
    name: 'getBlob', proof: true, args: [], inputs: [],
    body: [ledgerTyped(c(1), [{ var: 0, type: BLOB, enc: [1, 2] }], readCell(4, ALIGN[BLOB], [1, 2]))],
    result: prim(BLOB), outputs: [output(v(0), BLOB)],
  },
);
// getMaybe(g): a guarded typed read; when g is false nothing runs and the read is the identity.
misc.circuits.push({
  name: 'getMaybe', proof: true, args: [{ name: 'g', shape: { kind: 'bool' } }], inputs: [0],
  body: [
    { kind: 'constrain', expr: v(0), range: { kind: 'bool' } },
    ledgerTyped(v(0), [{ var: 1, type: K, enc: [2, 3, 4, 5, 6] }], readCell(0, ALIGN[K], [2, 3, 4, 5, 6])),
  ],
  result: prim(K), outputs: [output(v(1), K)],
});
// withHint(s, ask): a typed witness, asked only if `ask`; its point must be s·G either way.
misc.circuits.push({
  name: 'withHint', proof: false,
  args: [{ name: 's', shape: prim('Scalar<Secp256k1>') }, { name: 'ask', shape: { kind: 'bool' } }],
  inputs: [{ var: 0, type: 'Scalar<Secp256k1>' }, 1],
  body: [
    { kind: 'constrain', expr: v(1), range: { kind: 'bool' } },
    { kind: 'witnessTyped', guard: v(1), name: 'pointHint', args: [v(0), c(7)], shape: { kind: 'tuple', elems: [prim(K), { kind: 'uint', max: '255' }] },
      outs: [{ var: 2, type: K, range: null }, { var: 3, type: 'Scalar<BLS12-381>', range: { kind: 'bits', n: 8 } }] },
    bindVal(4, z('ecMulGen', [v(0)])),
    bindVal(5, z('condSelect', [v(1), v(2), v(4)])),
    { kind: 'constrainEq', a: v(5), b: v(4) },
    unpack('intoCoords', v(4), [6, 7]),
  ],
  result: { kind: 'tuple', elems: [prim(K), prim('Base<Secp256k1>'), { kind: 'uint', max: '255' }] },
  outputs: [output(v(5), K), output(v(6), 'Base<Secp256k1>'), v(3)],
});
// tick(): a typed witness with no results, given a Jubjub point; it only updates the private state.
misc.circuits.push({
  name: 'tick', proof: false, args: [], inputs: [],
  body: [{ kind: 'witnessTyped', guard: c(1), name: 'tick', args: [z('ecMulGen', [z('loadConstant', [], { type: JS, encoding: ['3'] })]), c(5)], shape: unit, outs: [] }],
  result: unit, outputs: [],
});
// bytesOps(b: Bytes<40>): keccak of the bytes, its two halves, a slice, a byte, a concatenation.
misc.circuits.push({
  name: 'bytesOps', proof: false, args: [{ name: 'b', shape: prim('Bytes<40>') }], inputs: [{ var: 0, type: 'Bytes<40>' }],
  body: [
    unpack('bytesIntoNatives', v(0), [2, 3]),
    bindVal(4, z('byteHash', [v(3), v(2)], { hash: 'keccak256', align: [B(40)] })),
    unpack('bytes32IntoLowHigh', v(4), [5, 6]),
    bindVal(7, z('slice', [v(0)], { start: 3, length: 30 })),
    bindVal(8, z('nth', [v(0)], { index: 39 })),
    bindVal(9, z('concat', [v(7), v(8)])),
    bindVal(10, z('byteHash', [v(5), v(6)], { hash: 'sha512', align: [F, F] })),
  ],
  result: tuple(['Bytes<32>', 'Field', 'Field', 'Bytes<31>', 'Byte', 'Bytes<64>']),
  outputs: [output(v(4), 'Bytes<32>'), v(5), v(6), output(v(9), 'Bytes<31>'), output(v(8), 'Byte'), output(v(10), 'Bytes<64>')],
});
// boolOps(a, b: Bool): xor, and, or of typed booleans; their equality as a native.
misc.circuits.push({
  name: 'boolOps', proof: false, args: [{ name: 'a', shape: prim('Bool') }, { name: 'b', shape: prim('Bool') }],
  inputs: [{ var: 0, type: 'Bool' }, { var: 1, type: 'Bool' }],
  body: [
    bindVal(2, z('boolXor', [v(0), z('boolAnd', [v(0), v(1)])])),
    bindVal(3, z('boolOr', [v(0), v(1), z('neg', [v(1)])])),
    { kind: 'bind', var: 4, hint: 'eq', expr: z('testEq', [v(0), v(1)]) },
  ],
  result: tuple(['Bool', 'Bool', 'Field']), outputs: [output(v(2), 'Bool'), output(v(3), 'Bool'), v(4)],
});
// shapes(x): typed values inside a struct and a vector, returned as they came.
{
  const S = {
    kind: 'struct', name: 'Sig', fieldNames: ['r', 's', 'n', 'keys'],
    fields: [prim('Point<Curve25519>'), prim('Scalar<Curve25519>'), F, { kind: 'vector', length: 2, elem: prim('Point<Secp256r1>') }],
  };
  const types = ['Point<Curve25519>', 'Scalar<Curve25519>', 'Field', 'Point<Secp256r1>', 'Point<Secp256r1>'];
  misc.circuits.push({
    name: 'shapes', proof: false, args: [{ name: 'x', shape: S }], inputs: types.map((t, i) => input(i, t)),
    body: [], result: S, outputs: types.map((t, i) => output(v(i), t)),
  });
}
// Failures: a typed equality that does not hold, an inverse of zero, a typed value used as a native.
misc.circuits.push(
  {
    name: 'mustBeIdentity', proof: false, args: [{ name: 'p', shape: prim(J) }], inputs: [{ var: 0, type: J }],
    body: [{ kind: 'constrainEq', a: v(0), b: z('loadConstant', [], { type: J, encoding: ['0', '1'] }) }], result: unit, outputs: [],
  },
  {
    name: 'inverse', proof: false, args: [{ name: 's', shape: prim('Scalar<Secp256r1>') }], inputs: [{ var: 0, type: 'Scalar<Secp256r1>' }],
    body: [bindVal(1, z('inv', [v(0)]))], result: prim('Scalar<Secp256r1>'), outputs: [output(v(1), 'Scalar<Secp256r1>')],
  },
  {
    name: 'nativeOfTyped', proof: false, args: [{ name: 's', shape: prim(JS) }], inputs: [{ var: 0, type: JS }],
    body: [{ kind: 'bind', var: 1, hint: 't', expr: { kind: 'add', a: v(0), b: c(1) } }], result: F, outputs: [v(1)],
  },
  {
    name: 'wrongOutputType', proof: false, args: [{ name: 's', shape: prim(JS) }], inputs: [{ var: 0, type: JS }],
    body: [], result: prim('Scalar<Secp256k1>'), outputs: [output(v(0), 'Scalar<Secp256k1>')], commCommitment: false,
  },
);

for (const spec of [ecArith, secp, misc]) {
  const dir = path.join(here, spec.name === 'typed_misc' ? 'misc' : spec.name);
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(path.join(dir, 'contract.json'), JSON.stringify(spec, null, 1) + '\n');
}
console.log('wrote', [ecArith, secp, misc].map((s) => `${s.name} (${s.circuits.length} circuits)`).join(', '));
