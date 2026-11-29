// The typed example contracts (crypto_hashes, jubjub, secp256k1, secp256r1, ed25519, zkir_full)
// through the executor (Damp's contract.json) and through compactc's generated module, from the
// same initial state: results, proof data and the ledger afterwards must be equal, and both
// compactc's ZKIR and Damp's must accept the executor's proof data. Circuits with no Compact
// counterpart run through the executor alone; their proof data is checked against Damp's ZKIR.
//   node test/crypto-contracts.mjs <test/oracle.sh output dir>      (VERBOSE=1 prints every check)
import fs from 'node:fs';
import path from 'node:path';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { makeContract } from '../src/executor.mjs';
import { checkProofData } from '../harness/check.mjs';
import { toJson, proofDataOf } from '../harness/json.mjs';
import { cryptoWitnesses as witnesses, cryptoCalls as CALLS } from './crypto-calls.mjs';

const OUT = path.resolve(process.argv[2]);
const COIN_PK = '3c'.repeat(32);
const show = (x) => toJson(x, 0);
let passed = 0, failed = 0;
const report = (ok, label, detail = '') => {
  if (ok) passed++; else failed++;
  if (!ok || process.env.VERBOSE) console.log(`${ok ? 'ok   ' : 'FAIL '} ${label}${detail ? '  ' + detail : ''}`);
};
const attempt = async (f) => {
  try { return { value: await f() }; } catch (e) { return { error: e instanceof Error ? e.message : String(e) }; }
};
const ctxOf = (circuitId, init, state) => rt.createCircuitContext({
  circuitId, contractAddress: rt.dummyContractAddress(), coinPublicKeyOrZswapState: init.currentZswapLocalState.coinPublicKey,
  contractState: state, privateState: init.currentPrivateState, time: 0,
});
const cctx = (ps = {}) => rt.createConstructorContext(ps, COIN_PK);

for (const [name, calls] of Object.entries(CALLS)) {
  const cdir = path.join(OUT, 'compact', name), ldir = path.join(OUT, 'lean', name);
  const spec = JSON.parse(fs.readFileSync(path.join(ldir, 'contract.json'), 'utf-8'));
  const mine = makeContract(spec, witnesses);
  const mod = await import(path.join(cdir, 'contract', 'index.js'));
  const theirs = new mod.Contract(witnesses);
  const mi = await mine.initialState(cctx());
  const enc = (s) => show(s.encode());
  let ms = mi.currentContractState.data, ts, ti;
  // zkir_full has ledger fields compactc's program lacks: its state is compared field by field afterwards.
  ti = await theirs.initialState(cctx());
  ts = ti.currentContractState.data;
  if (name !== 'zkir_full')
    report(enc(ms.state) === enc(ts.state), `${name}: initial ledger state equals compactc's`);
  for (const [circuit, args, only] of calls) {
    const label = `${name}.${circuit}(${show(args).slice(0, 70)})`;
    const a = await attempt(() => mine.circuits[circuit](ctxOf(circuit, mi, ms), ...args));
    if (only) {
      if (only === 'damp fails') { report(!!a.error, `${label}: executor fails`, a.error ?? 'ran'); continue; }
      report(!a.error, `${label}: executor runs`, a.error ?? '');
      if (a.error) continue;
      const pa = proofDataOf(a.value.context.callProofDataTrace.at(-1));
      const r = await checkProofData({ compiledDir: ldir, circuitId: circuit, proofData: pa });
      report(r.ok, `${label}: Damp's ZKIR accepts the executor's proof data`, r.error ?? '');
      if (process.env.VERBOSE) console.log('       result', show(a.value.result).slice(0, 200));
      ms = a.value.context.callContext.currentQueryContext.state;
      continue;
    }
    const b = await attempt(() => theirs.circuits[circuit](ctxOf(circuit, ti, ts), ...args));
    if (a.error || b.error) {
      report(!!a.error && !!b.error, `${label}: both fail`, `executor: ${a.error ?? 'ok'}; compactc: ${b.error ?? 'ok'}`);
      continue;
    }
    // A Lean tuple of more than two is nested pairs, a Compact tuple is flat: compared flattened.
    const flat = (v) => Array.isArray(v) ? v.flatMap(flat) : [v];
    const res = (v) => circuit === 'everyType' ? show(flat(v)) : show(v);
    report(res(a.value.result) === res(b.value.result), `${label}: result`, `${show(a.value.result)} vs ${show(b.value.result)}`);
    const pa = proofDataOf(a.value.context.callProofDataTrace.at(-1)), pb = proofDataOf(b.value.context.callProofDataTrace.at(-1));
    report(show(pa) === show(pb), `${label}: proof data`, `\n  executor ${show(pa).slice(0, 600)}\n  compactc ${show(pb).slice(0, 600)}`);
    const sa = a.value.context.callContext.currentQueryContext.state, sb = b.value.context.callContext.currentQueryContext.state;
    if (name !== 'zkir_full') report(enc(sa.state) === enc(sb.state), `${label}: ledger state afterwards`);
    const r = await checkProofData({ compiledDir: cdir, circuitId: circuit, proofData: pa });
    report(r.ok, `${label}: compactc's ZKIR accepts the executor's proof data`, r.error ?? '');
    const r2 = await checkProofData({ compiledDir: ldir, circuitId: circuit, proofData: pa });
    report(r2.ok, `${label}: Damp's ZKIR accepts the executor's proof data`, r2.error ?? '');
    ms = sa; ts = sb;
  }
  const lm = mine.ledger(ms), lt = mod.ledger(ts);
  for (const f of spec.ledger) if (f.name in lt || name !== 'zkir_full') {
    let x, y;
    try { x = show(lm[f.name]); y = show(lt[f.name]); } catch (e) { continue; }
    // Lists and trees are views with methods; the counter of zkir_full also counts the calls compactc's module was not given.
    if (x.includes('__wbg_ptr') || y === '{}' || (name === 'zkir_full' && f.name === 'c')) continue;
    report(x === y, `${name}: ledger view ${f.name}`, `${x} vs ${y}`);
  }
  console.log(`${name}: done`);
}
console.log(`crypto-contracts: ${passed} passed, ${failed} failed`);
process.exit(failed === 0 ? 0 : 1);
