// Typed contracts end to end through the executor: the hand-written typed
// contract.json fixtures of fixtures/typed (written by fixtures/typed/make.mjs;
// the typed example contracts Damp builds are tested by test/crypto-contracts.mjs
// and test/conformance.mjs). Needs no compiler output.
//
//   1. e2e_ec_arith and e2e_secp256k1_ecdsa (setKey, ethAddress): the same
//      calls through the executor and through compactc's generated module
//      (fixtures/typed/<probe>/contract/index.js, compactc 0.36.1), from the
//      same initial state, which must be equal. Each call must succeed or fail
//      in both; when it succeeds the results, the proof data and the ledger
//      state afterwards must be identical, and Midnight's ZKIR checker must
//      accept the executor's proof data against compactc's ZKIR for the
//      circuit (fixtures/typed/<probe>/zkir), and reject it with the output
//      changed.
//   2. typed_misc: typed ledger reads (guarded too; a Bytes<40> written to a
//      cell and read back), typed witnesses (asked, not asked, no results,
//      dishonest), every unpack op, Bool / Byte / Bytes<N> values, typed
//      values in structs and vectors, the failures.
//      Values are compared with ones computed with the runtime's primitives;
//      the proof data of each successful call is checked by the real checker
//      against ZKIR written here for the same circuit.
//   3. The .d.ts for the typed fixtures, against compactc's index.d.ts.
//
// Usage: node test/typed-contract.mjs        (VERBOSE=1 prints every check)

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { makeContract, typed as T } from '../src/executor.mjs';
import { generateDts } from '../src/dts.mjs';
import { checkProofData } from '../harness/check.mjs';
import { toJson, proofDataOf } from '../harness/json.mjs';
import { parsePreimage } from './preimage.mjs';
import { P, imm, report, done, checkAll } from './typed-lib.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(here, '..', 'fixtures', 'typed');
const COIN_PK = '3c'.repeat(32);
const show = (x) => toJson(x, 0);
const M = T.FF_MODULUS;

const attempt = async (f) => {
  try { return { value: await f() }; } catch (e) { return { error: e instanceof Error ? e.message : String(e) }; }
};
const ctxOf = (circuitId, init, state) => rt.createCircuitContext({
  circuitId, contractAddress: rt.dummyContractAddress(), coinPublicKeyOrZswapState: init.currentZswapLocalState.coinPublicKey,
  contractState: state, privateState: init.currentPrivateState, time: 0,
});
const cctx = (ps = {}) => rt.createConstructorContext(ps, COIN_PK);
const spec = (name) => JSON.parse(fs.readFileSync(path.join(FIX, name, 'contract.json'), 'utf-8'));
const preimageOf = (pd, key) => parsePreimage(rt.proofDataIntoSerializedPreimage(pd.input, pd.output, pd.publicTranscript, pd.privateTranscriptOutputs, key));

/** The proof data with its output changed in its first atom, kept a valid atom (no trailing zero byte). */
function tampered(pd) {
  const out = structuredClone(pd);
  const v = out.output.value;
  const a = v[0];
  if (a.length === 0) v[0] = Uint8Array.of(1);
  else if (a.length > 1 || a[0] > 1) a[0] ^= 1;
  else v[0] = new Uint8Array(0);
  return out;
}

// ---------------------------------------------------------------- sample values

const J = rt.ecMulGenerator(5n), J2 = rt.ecMulGenerator(11n);
const K = rt.secp256k1MulGenerator(3n), K2 = rt.secp256k1MulGenerator(10n);
const R = rt.secp256r1MulGenerator(3n), R2 = rt.secp256r1MulGenerator(10n);
const C = rt.curve25519MulGenerator(3n), C2 = rt.curve25519MulGenerator(10n);
const ID = { x: 0n, y: 0n, identity: true };
const bytes = (n, seed = 1) => Uint8Array.from({ length: n }, (_, i) => (i * 37 + seed * 11 + 1) & 0xff);

// ---------------------------------------------------------------- 1. against compactc

const E2E_CALLS = {
  e2e_ec_arith: [
    ['jAdd', [J, J2]], ['jAdd', [J, { x: 0n, y: 1n }]], ['jMul', [J, 123456789n]], ['jMul', [J, M['Scalar<Jubjub>'] - 1n]], ['jMulGen', [77n]],
    ['jMulGen', [0n]], ['jNeg', [J]], ['jX', [J]], ['jY', [J2]], ['jConstruct', [J.x, J.y]], ['jMulField', [J, P - 1n]],
    ['jCombo', [J, J2, 5n, 9n]], ['jHashToCurve', [bytes(32)]], ['jHashToCurve', [new Uint8Array(32)]],
    ['kAdd', [K, K2]], ['kAdd', [K, ID]], ['kAdd', [K, { ...K, y: T.SW.Secp256k1.p - K.y }]], ['kAdd', [K, K]], ['kMul', [K, 99n]], ['kMul', [ID, 5n]],
    ['kMul', [K, 0n]], ['kMulGen', [M['Scalar<Secp256k1>'] - 1n]], ['kMulGen', [0n]], ['kX', [K]], ['kY', [K2]], ['kX', [ID]],
    ['rAdd', [R, R2]], ['rMul', [R, 12345n]], ['rMulGen', [3n]], ['rX', [R]], ['rY', [R]], ['rY', [ID]],
    ['cAdd', [C, C2]], ['cMul', [C, 2n]], ['cMul', [C, M['Scalar<Curve25519>'] - 1n]], ['cMulGen', [10n]], ['cMulGen', [0n]], ['cX', [C]], ['cY', [C]],
    // compactc's JS does not check that a constructed point is on the curve (its ZKIR does); the executor does, as Lean.
    ['jConstruct', [1n, 2n], 'executor only'],
  ],
  e2e_secp256k1_ecdsa: [
    ['setKey', [K]], ['setKey', [ID]], ['ethAddress', [K2]], ['ethAddress', [rt.secp256k1MulGenerator(1n)]], ['ethAddress', [ID]],
  ],
};

for (const [name, calls] of Object.entries(E2E_CALLS)) {
  const dir = path.join(FIX, name);
  const mine = makeContract(spec(name), {});
  const mod = await import(path.join(dir, 'contract', 'index.js'));
  const theirs = new mod.Contract({});
  const mi = await mine.initialState(cctx()), ti = await theirs.initialState(cctx());
  const enc = (s) => show(s.encode());
  report(enc(mi.currentContractState.data.state) === enc(ti.currentContractState.data.state), `${name}: initial ledger state equals compactc's`);
  let ms = mi.currentContractState.data, ts = ti.currentContractState.data;
  for (const [circuit, args, only] of calls) {
    const label = `${name}.${circuit}(${show(args).slice(0, 80)})`;
    const a = await attempt(() => mine.circuits[circuit](ctxOf(circuit, mi, ms), ...args));
    const b = await attempt(() => theirs.circuits[circuit](ctxOf(circuit, ti, ts), ...args));
    if (only) {
      report(!!a.error && !b.error, `${label}: executor rejects, compactc's JS does not`, a.error ?? '');
      continue;
    }
    if (a.error || b.error) {
      report(!!a.error && !!b.error, `${label}: both fail`, `executor: ${a.error ?? 'ok'}; compactc: ${b.error ?? 'ok'}`);
      continue;
    }
    report(show(a.value.result) === show(b.value.result), `${label}: result`, `${show(a.value.result)} vs ${show(b.value.result)}`);
    const pa = proofDataOf(a.value.context.callProofDataTrace.at(-1)), pb = proofDataOf(b.value.context.callProofDataTrace.at(-1));
    report(show(pa) === show(pb), `${label}: proof data`, `\n  executor ${show(pa)}\n  compactc ${show(pb)}`);
    const sa = a.value.context.callContext.currentQueryContext.state, sb = b.value.context.callContext.currentQueryContext.state;
    report(enc(sa.state) === enc(sb.state), `${label}: ledger state afterwards`);
    const r = await checkProofData({ compiledDir: dir, circuitId: circuit, proofData: pa });
    report(r.ok, `${label}: compactc's ZKIR accepts the executor's proof data`, r.error ?? '');
    if (pa.output.value.length > 0) {
      const bad = await checkProofData({ compiledDir: dir, circuitId: circuit, proofData: tampered(pa) });
      report(!bad.ok, `${label}: and rejects it with the output changed`);
    }
    ms = sa; ts = sb;
  }
  // The ledger as JS values: the executor's view agrees with compactc's `ledger()`.
  const lm = mine.ledger(ms), lt = mod.ledger(ts);
  for (const f of spec(name).ledger) report(show(lm[f.name]) === show(lt[f.name]), `${name}: ledger view ${f.name}`, `${show(lm[f.name])} vs ${show(lt[f.name])}`);
}

// ---------------------------------------------------------------- 2. typed_misc

const miscSpec = spec('misc');
const witnessLog = [];
let hint = () => rt.secp256k1MulGenerator(0xabcdefn);
let hintN = 200n;
const witnesses = {
  pointHint: (ctx, ...args) => { witnessLog.push(['pointHint', args]); return [ctx.privateState, [hint(args), hintN]]; },
  tick: (ctx, ...args) => { witnessLog.push(['tick', args]); return [{ ticks: (ctx.privateState.ticks ?? 0) + 1 }, []]; },
};
const traces = [];
const misc = makeContract(miscSpec, witnesses, { trace: (r) => traces.push(r) });
const mi = await misc.initialState(cctx({ ticks: 0 }));
let state = mi.currentContractState.data;
const run = async (circuit, args, ps = mi.currentPrivateState) =>
  attempt(() => misc.circuits[circuit](rt.createCircuitContext({
    circuitId: circuit, contractAddress: rt.dummyContractAddress(), coinPublicKeyOrZswapState: COIN_PK,
    contractState: state, privateState: ps, time: 0,
  }), ...args));
const lastTrace = () => traces.at(-1);

// ZKIR for the misc circuits, as the emitter would write it.
const A = (kind, n) => ({ kind, n });
const code = { field: -2n };
const ALIGN = {
  'Point<Secp256k1>': [24, 8, 24, 8, 'field'], 'Bytes<20>': [20], Bool: [1], 'Scalar<Jubjub>': ['field'],
};
const codes = (t) => ALIGN[t].map((a) => imm(a === 'field' ? code.field : BigInt(a)));
const regs = (h, from, n) => Array.from({ length: n }, (_, i) => `%${h}.${from + i}`);
const ZKIR = {};
{
  const T4 = ['Point<Secp256k1>', 'Bytes<20>', 'Bool', 'Scalar<Jubjub>'];
  // setAll
  let k = 4;
  const ins = [];
  T4.forEach((t, i) => {
    const f = regs('f', k, ALIGN[t].length); k += f.length;
    ins.push({ op: 'encode', input: `%a.${i}`, outputs: f });
    ins.push({ op: 'impact', guard: '0x01', inputs: ['0x10', '0x01', '0x01', '0x01', imm(BigInt(i))] });
    ins.push({ op: 'impact', guard: '0x01', inputs: ['0x11', '0x01', imm(BigInt(ALIGN[t].length)), ...codes(t), ...f] });
    ins.push({ op: 'impact', guard: '0x01', inputs: ['0x91'] });
  });
  ZKIR.setAll = { inputs: T4.map((t, i) => ({ name: `%a.${i}`, type: t })), outputs: [], instructions: [...ins, { op: 'output', vals: [] }] };
  // getAll
  k = 10;
  const gi = [];
  T4.forEach((t, i) => {
    const f = regs('f', k, ALIGN[t].length); k += f.length;
    gi.push({ op: 'public_input', type: t, output: `%r.${i}`, guard: null });
    gi.push({ op: 'encode', input: `%r.${i}`, outputs: f });
    gi.push({ op: 'impact', guard: '0x01', inputs: ['0x30'] });
    gi.push({ op: 'impact', guard: '0x01', inputs: ['0x50', '0x01', '0x01', imm(BigInt(i))] });
    gi.push({ op: 'impact', guard: '0x01', inputs: ['0x0c', imm(BigInt(ALIGN[t].length)), ...codes(t), ...f] });
  });
  ZKIR.getAll = { inputs: [], outputs: T4, instructions: [...gi, { op: 'output', vals: T4.map((_, i) => `%r.${i}`) }] };
  // getMaybe
  const f = regs('f', 2, 5);
  ZKIR.getMaybe = {
    inputs: [{ name: '%g.0', type: 'Scalar<BLS12-381>' }], outputs: ['Point<Secp256k1>'],
    instructions: [
      { op: 'constrain_to_boolean', val: '%g.0' },
      { op: 'public_input', type: 'Point<Secp256k1>', output: '%p.1', guard: '%g.0' },
      { op: 'encode', input: '%p.1', outputs: f },
      { op: 'impact', guard: '%g.0', inputs: ['0x30'] },
      { op: 'impact', guard: '%g.0', inputs: ['0x50', '0x01', '0x01', '0x00'] },
      { op: 'impact', guard: '%g.0', inputs: ['0x0c', '0x05', ...codes('Point<Secp256k1>'), ...f] },
      { op: 'output', vals: ['%p.1'] },
    ],
  };
}
{
  // setBlob, getBlob: the cell of a typed Bytes<40> is two atoms, 31 bytes and 9.
  const cell = ['0x02', imm(31n), imm(9n)];
  ZKIR.setBlob = {
    inputs: [{ name: '%b.0', type: 'Bytes<40>' }], outputs: [],
    instructions: [
      { op: 'encode', input: '%b.0', outputs: ['%f.1', '%f.2'] },
      { op: 'impact', guard: '0x01', inputs: ['0x10', '0x01', '0x01', '0x01', '0x04'] },
      { op: 'impact', guard: '0x01', inputs: ['0x11', '0x01', ...cell, '%f.1', '%f.2'] },
      { op: 'impact', guard: '0x01', inputs: ['0x91'] },
      { op: 'output', vals: [] },
    ],
  };
  ZKIR.getBlob = {
    inputs: [], outputs: ['Bytes<40>'],
    instructions: [
      { op: 'public_input', type: 'Bytes<40>', output: '%r.0', guard: null },
      { op: 'encode', input: '%r.0', outputs: ['%f.1', '%f.2'] },
      { op: 'impact', guard: '0x01', inputs: ['0x30'] },
      { op: 'impact', guard: '0x01', inputs: ['0x50', '0x01', '0x01', '0x04'] },
      { op: 'impact', guard: '0x01', inputs: ['0x0c', ...cell, '%f.1', '%f.2'] },
      { op: 'output', vals: ['%r.0'] },
    ],
  };
}
ZKIR.withHint = {
  inputs: [{ name: '%s.0', type: 'Scalar<Secp256k1>' }, { name: '%a.1', type: 'Scalar<BLS12-381>' }],
  outputs: ['Point<Secp256k1>', 'Base<Secp256k1>', 'Scalar<BLS12-381>'],
  instructions: [
    { op: 'constrain_to_boolean', val: '%a.1' },
    { op: 'private_input', type: 'Point<Secp256k1>', output: '%w.2', guard: '%a.1' },
    { op: 'private_input', type: 'Scalar<BLS12-381>', output: '%n.3', guard: '%a.1' },
    { op: 'constrain_bits', val: '%n.3', bits: 8 },
    { op: 'ec_mul_generator', output: '%g.4', scalar: '%s.0' },
    { op: 'cond_select', output: '%c.5', bit: '%a.1', a: '%w.2', b: '%g.4' },
    { op: 'constrain_eq', a: '%c.5', b: '%g.4' },
    { op: 'into_coordinates', outputs: ['%x.6', '%y.7'], point: '%g.4' },
    { op: 'output', vals: ['%c.5', '%x.6', '%n.3'] },
  ],
};
ZKIR.bytesOps = {
  inputs: [{ name: '%b.0', type: 'Bytes<40>' }], outputs: ['Bytes<32>', 'Scalar<BLS12-381>', 'Scalar<BLS12-381>', 'Bytes<31>', 'Byte', 'Bytes<64>'],
  instructions: [
    { op: 'bytes_into_natives', outputs: ['%l.1', '%l.2'], bytes: '%b.0' },
    { op: 'keccak256', output: '%h.3', alignment: [{ tag: 'atom', value: { tag: 'bytes', length: 40 } }], inputs: ['%l.2', '%l.1'] },
    { op: 'bytes32_into_low_high', outputs: ['%lo.4', '%hi.5'], bytes: '%h.3' },
    { op: 'slice', output: '%s.6', bytes: '%b.0', start: 3, len: 30 },
    { op: 'nth', output: '%n.7', bytes: '%b.0', index: 39 },
    { op: 'concat', output: '%c.8', inputs: ['%s.6', '%n.7'] },
    { op: 'sha512', output: '%d.9', alignment: [{ tag: 'atom', value: { tag: 'field' } }, { tag: 'atom', value: { tag: 'field' } }], inputs: ['%lo.4', '%hi.5'] },
    { op: 'output', vals: ['%h.3', '%lo.4', '%hi.5', '%c.8', '%n.7', '%d.9'] },
  ],
};
ZKIR.boolOps = {
  inputs: [{ name: '%a.0', type: 'Bool' }, { name: '%b.1', type: 'Bool' }], outputs: ['Bool', 'Bool', 'Scalar<BLS12-381>'],
  instructions: [
    { op: 'and', output: '%y.2', inputs: ['%a.0', '%b.1'] },
    { op: 'xor', output: '%x.3', inputs: ['%a.0', '%y.2'] },
    { op: 'neg', output: '%nb.4', a: '%b.1' },
    { op: 'or', output: '%o.5', inputs: ['%a.0', '%b.1', '%nb.4'] },
    { op: 'test_eq', output: '%e.6', a: '%a.0', b: '%b.1' },
    { op: 'output', vals: ['%x.3', '%o.5', '%e.6'] },
  ],
};
{
  const types = ['Point<Curve25519>', 'Scalar<Curve25519>', 'Scalar<BLS12-381>', 'Point<Secp256r1>', 'Point<Secp256r1>'];
  ZKIR.shapes = { inputs: types.map((t, i) => ({ name: `%x.${i}`, type: t })), outputs: types, instructions: [{ op: 'output', vals: types.map((_, i) => `%x.${i}`) }] };
}
ZKIR.tick = { inputs: [], outputs: [], instructions: [{ op: 'output', vals: [] }] };
ZKIR.inverse = {
  inputs: [{ name: '%s.0', type: 'Scalar<Secp256r1>' }], outputs: ['Scalar<Secp256r1>'],
  instructions: [{ op: 'inv', output: '%i.1', a: '%s.0' }, { op: 'output', vals: ['%i.1'] }],
};
ZKIR.mustBeIdentity = {
  inputs: [{ name: '%p.0', type: 'Point<Jubjub>' }], outputs: [],
  instructions: [{ op: 'load_constant', type: 'Point<Jubjub>', encoding: ['0x00', '0x01'], output: '%i.1' }, { op: 'constrain_eq', a: '%p.0', b: '%i.1' }, { op: 'output', vals: [] }],
};

const checks = [];   // proof data to run through the real checker: { label, circuit, pd, want }
const expectOk = async (circuit, args, label, check) => {
  const r = await run(circuit, args);
  report(!r.error, `misc.${label}: succeeds`, r.error ?? '');
  if (r.error) return null;
  if (check) check(r.value.result, r.value);
  if (ZKIR[circuit]) {
    checks.push({ label: `misc.${label}`, circuit, pd: proofDataOf(r.value.proofData), want: true });
    if (r.value.proofData.output.value.length > 0) checks.push({ label: `misc.${label}, output changed`, circuit, pd: tampered(proofDataOf(r.value.proofData)), want: false });
  }
  return r.value;
};
const expectFail = async (circuit, args, label, at) => {
  const r = await run(circuit, args);
  report(!!r.error && (at === undefined || lastTrace().failure?.at === at), `misc.${label}: fails${at === undefined ? '' : ` at ${at}`}`,
    r.error ? `${show(lastTrace().failure)}` : `succeeded with ${show(r.value.result)}`);
};

// The four cells start at their defaults.
const view0 = misc.ledger(state);
report(show([view0.pk, view0.tag, view0.flag, view0.js]) === show([ID, new Uint8Array(20), false, 0n]), 'misc: initial ledger view is the defaults', show([view0.pk, view0.tag, view0.flag, view0.js]));
await expectOk('getAll', [], 'getAll() of the defaults', (res) => report(show(res) === show([ID, new Uint8Array(20), false, 0n]), 'misc.getAll() of the defaults: result'));
const tag = bytes(20, 7);
const set = await expectOk('setAll', [K, tag, true, M['Scalar<Jubjub>'] - 1n], 'setAll');
if (set) {
  // The circuit inputs are the Lean encodings of the arguments, as the runtime serializes them.
  const pre = preimageOf(set.proofData, 'setAll');
  const want = [['Point<Secp256k1>', K], ['Bytes<20>', tag], ['Bool', true], ['Scalar<Jubjub>', M['Scalar<Jubjub>'] - 1n]]
    .flatMap(([t, js]) => T.encodeVal(T.valOfJs(T.parseType(t), js)));
  report(show(pre.inputs) === show(want), 'misc.setAll: preimage inputs are the encodings', `${show(pre.inputs)} vs ${show(want)}`);
  report(show(lastTrace().inputs) === show(want), 'misc.setAll: trace inputs are the encodings');
  state = set.context.callContext.currentQueryContext.state;
  const view = misc.ledger(state);
  report(show([view.pk, view.tag, view.flag, view.js]) === show([K, tag, true, M['Scalar<Jubjub>'] - 1n]), 'misc: ledger view after setAll');
  // The cells hold what compactc's descriptors write for the same values.
  const cell = (i) => show(state.state.asArray()[i].asCell());
  const d = [[rt.CompactTypeSecp256k1Point, K], [new rt.CompactTypeBytes(20), tag], [rt.CompactTypeBoolean, true], [rt.CompactTypeJubjubScalar, M['Scalar<Jubjub>'] - 1n]];
  d.forEach(([desc, js], i) => report(cell(i) === show({ value: desc.toValue(js), alignment: desc.alignment() }), `misc: cell ${i} as compact-runtime's descriptor writes it`));
}
await expectOk('getAll', [], 'getAll()', (res) => report(show(res) === show([K, tag, true, M['Scalar<Jubjub>'] - 1n]), 'misc.getAll(): result'));
await expectOk('getMaybe', [true], 'getMaybe(true)', (res, v) => {
  report(show(res) === show(K), 'misc.getMaybe(true): result');
  report(v.proofData.publicTranscript.length === 3, 'misc.getMaybe(true): three instructions ran');
});
await expectOk('getMaybe', [false], 'getMaybe(false)', (res, v) => {
  report(show(res) === show(ID), 'misc.getMaybe(false): the default (identity)');
  report(v.proofData.publicTranscript.length === 0, 'misc.getMaybe(false): nothing ran');
  report(lastTrace().groups.length === 3 && lastTrace().groups.every((g) => !g.active && g.vals.every((x) => x === 0n)), 'misc.getMaybe(false): zeroed public inputs');
});
// Typed witnesses.
const s = 0xabcdefn;
witnessLog.length = 0;
await expectOk('withHint', [s, true], 'withHint(s, true)', (res, v) => {
  const G = rt.secp256k1MulGenerator(s);
  report(show(res) === show([G, G.x, 200n]), 'misc.withHint(s, true): result', show(res));
  const enc = T.encodeVal(T.valOfJs(T.parseType('Scalar<Secp256k1>'), s));
  report(show(witnessLog.at(-1)) === show(['pointHint', [...enc, 7n]]), 'misc.withHint: the witness gets the encoded arguments', show(witnessLog.at(-1)));
  const pre = preimageOf(v.proofData, 'withHint');
  report(show(pre.privateTranscript) === show([...T.encodeVal(T.valOfJs(T.parseType('Point<Secp256k1>'), G)), 200n]), 'misc.withHint: private transcript is the encoded result');
  report(show(v.proofData.privateTranscriptOutputs[0]) === show({
    value: [...rt.CompactTypeSecp256k1Point.toValue(G), ...new rt.CompactTypeUnsignedInteger(255n, 1).toValue(200n)],
    alignment: [...rt.CompactTypeSecp256k1Point.alignment(), ...new rt.CompactTypeUnsignedInteger(255n, 1).alignment()],
  }), 'misc.withHint: private transcript output as compactc records it');
});
witnessLog.length = 0;
await expectOk('withHint', [s, false], 'withHint(s, false)', (res, v) => {
  report(witnessLog.length === 0, 'misc.withHint(s, false): the witness is not asked');
  report(show(res) === show([rt.secp256k1MulGenerator(s), rt.secp256k1MulGenerator(s).x, 0n]), 'misc.withHint(s, false): result');
  report(v.proofData.privateTranscriptOutputs.length === 0, 'misc.withHint(s, false): nothing recorded');
});
hint = () => K2;
await expectFail('withHint', [s, true], 'withHint with a dishonest point', 4);
hint = () => ({ x: 1n, y: 2n, identity: false });
await expectFail('withHint', [s, true], 'withHint with a point off the curve', 1);
hint = () => ({ x: 1n, y: 2n });
await expectFail('withHint', [s, true], 'withHint with a point of the wrong form', 1);
hint = () => rt.secp256k1MulGenerator(s);
hintN = 256n;
await expectFail('withHint', [s, true], 'withHint with a number out of range', 1);
hintN = 200n;
{
  const r = await run('tick', [], { ticks: 4 });
  report(!r.error && r.value.context.callContext.currentPrivateState.ticks === 5, 'misc.tick: the witness updates the private state', r.error ?? '');
  const G3 = rt.ecMulGenerator(3n);
  report(show(witnessLog.at(-1)) === show(['tick', [G3.x, G3.y, 5n]]), 'misc.tick: its arguments are the encoded point and the native', show(witnessLog.at(-1)));
}
// A typed Bytes<40> through a cell: two field elements, in the order of its encoding.
const b40 = bytes(40, 9);
report(show(misc.ledger(state).blob) === show(new Uint8Array(40)), 'misc: the blob starts as 40 zero bytes');
await expectOk('getBlob', [], 'getBlob() of the default', (res) => report(show(res) === show(new Uint8Array(40)), 'misc.getBlob() of the default: result'));
{
  const set = await expectOk('setBlob', [b40], 'setBlob');
  if (set) {
    state = set.context.callContext.currentQueryContext.state;
    const enc = T.encodeVal(T.valOfJs(T.parseType('Bytes<40>'), b40));
    report(show(preimageOf(set.proofData, 'setBlob').inputs) === show(enc), 'misc.setBlob: preimage inputs are the encoding');
    report(show(misc.ledger(state).blob) === show(b40), 'misc: ledger view of the blob after setBlob');
    const cell = state.state.asArray()[4].asCell();
    report(show(cell.alignment) === show([31, 9].map((length) => ({ tag: 'atom', value: { tag: 'bytes', length } }))), 'misc: the blob cell is aligned one atom per element');
    report(show(cell.value.map((a) => Array.from(a))) === show([Array.from(b40.slice(0, 31)), Array.from(b40.slice(31))]), 'misc: the blob cell holds the bytes in order');
  }
  await expectOk('getBlob', [], 'getBlob()', (res, v) => {
    report(show(res) === show(b40), 'misc.getBlob(): the bytes written');
    const enc = T.encodeVal(T.valOfJs(T.parseType('Bytes<40>'), b40));
    report(show(preimageOf(v.proofData, 'getBlob').publicTranscriptOutputs) === show(enc), 'misc.getBlob(): the transcript holds the encoding');
  });
}
// Bytes, booleans, shapes.
await expectOk('bytesOps', [b40], 'bytesOps', (res) => {
  const h = rt.keccak256(new rt.CompactTypeBytes(40), b40);
  const lo = T.bytesToNatives(Array.from(h.slice(0, 31)))[0], hi = BigInt(h[31]);
  const d = rt.sha512(new rt.CompactTypeVector(2, rt.CompactTypeField), [lo, hi]);
  report(show(res) === show([h, lo, hi, Uint8Array.from([...b40.slice(3, 33), b40[39]]), BigInt(b40[39]), d]), 'misc.bytesOps: result', show(res));
});
for (const [a, b] of [[false, false], [false, true], [true, false], [true, true]]) {
  await expectOk('boolOps', [a, b], `boolOps(${a}, ${b})`, (res) => report(show(res) === show([a !== (a && b), a || b || !b, a === b ? 1n : 0n]), `misc.boolOps(${a}, ${b}): result`));
}
const sig = { r: C, s: M['Scalar<Curve25519>'] - 1n, n: P - 1n, keys: [R, ID] };
await expectOk('shapes', [sig], 'shapes', (res) => report(show(res) === show(sig), 'misc.shapes: round trip'));
// Failures, where the Lean definition fails.
await expectOk('mustBeIdentity', [{ x: 0n, y: 1n }], 'mustBeIdentity(identity)');
await expectFail('mustBeIdentity', [J], 'mustBeIdentity(J)', 0);
await expectOk('inverse', [5n], 'inverse(5)', (res) => report(res === rt.secp256r1ScalarInv(5n), 'misc.inverse(5): result'));
await expectFail('inverse', [0n], 'inverse(0)', 0);
await expectFail('nativeOfTyped', [3n], 'a typed value as a native', 0);
await expectFail('wrongOutputType', [3n], 'an output of another type', 'outputs');
await expectFail('shapes', [{ ...sig, keys: [R, { x: 1n, y: 1n, identity: false }] }], 'shapes with a point off the curve', 'inputs');
await expectFail('shapes', [{ ...sig, s: M['Scalar<Curve25519>'] }], 'shapes with a scalar out of range', 'arguments');
await expectFail('shapes', [{ ...sig, keys: [R] }], 'shapes with a short vector', undefined);
await expectFail('setAll', [K, bytes(19), true, 0n], 'setAll with a short tag', 'arguments');
await expectFail('setAll', [K, tag, 1n, 0n], 'setAll with a number for a Bool', 'arguments');

// The real checker on the misc proof data.
const results = checkAll(checks.map((c) => {
  const z = ZKIR[c.circuit];
  const pre = preimageOf(c.pd, c.circuit);
  return { ...z, comm: true, pre: { inputs: pre.inputs, priv: pre.privateTranscript, ptIn: pre.publicTranscriptInputs, ptOut: pre.publicTranscriptOutputs, binding: pre.bindingInput, commitment: pre.commitment, key: c.circuit } };
}));
checks.forEach((c, i) => report(results[i].ok === c.want, `zkir check: ${c.label}: ${c.want ? 'accepts' : 'rejects'}`, results[i].ok ? 'accepted' : results[i].error));

// ---------------------------------------------------------------- 3. .d.ts

{
  const ours = generateDts(spec('e2e_ec_arith'));
  const theirs = fs.readFileSync(path.join(FIX, 'e2e_ec_arith', 'contract', 'index.d.ts'), 'utf-8');
  const norm = (s) => s.replace(/__compactRuntime\./g, 'rt.').replace(/\s+/g, ' ');
  for (const c of spec('e2e_ec_arith').circuits) {
    const m = new RegExp(`${c.name}\\(context: [^,]*CircuitContext<PS>,?([^)]*)\\): Promise<[^,]*CircuitResults?<PS, (.*?)>>;`).exec(norm(theirs));
    const o = new RegExp(`${c.name}\\(context: rt.CircuitContext<PS>,?([^)]*)\\): Promise<CircuitResult<PS, (.*?)>>;`).exec(norm(ours));
    const types = (args) => args.split(',').map((a) => a.split(':').slice(1).join(':').trim()).filter((x) => x);
    report(!!m && !!o && show(types(m[1])) === show(types(o[1])) && m[2].trim() === o[2].trim(), `dts: ${c.name} as compactc's index.d.ts`,
      `${m && show([types(m[1]), m[2]])} vs ${o && show([types(o[1]), o[2]])}`);
  }
  const md = generateDts(miscSpec);
  for (const line of [
    'export type Sig = {', '  r: rt.Curve25519Point;', '  s: bigint;', '  keys: rt.Secp256r1Point[]; /* length 2 */',
    'pointHint(context: rt.WitnessContext<unknown, PS>, ...args: bigint[]): [PS, [rt.Secp256k1Point, bigint]];',
    'tick(context: rt.WitnessContext<unknown, PS>, ...args: bigint[]): [PS, []];',
    'getAll(context: rt.CircuitContext<PS>): Promise<CircuitResult<PS, [rt.Secp256k1Point, Uint8Array, boolean, bigint]>>;',
    'bytesOps(context: rt.CircuitContext<PS>, b: Uint8Array): Promise<CircuitResult<PS, [Uint8Array, bigint, bigint, Uint8Array, bigint, Uint8Array]>>;',
  ]) report(md.includes(line), `dts misc: ${line.trim()}`);
}

done('typed-contract');
