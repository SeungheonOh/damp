// Calls at every optimization level, failing ones included, against `--no-opt`.
//
// The soundness theorems compare what a completed call leaves; this test also
// looks at calls that fail. For each call, at each level:
//   * the call completes exactly when it does at --no-opt;
//   * the questions asked of the witnesses (user witnesses and cross-contract
//     calls: name and argument field elements, in order; not the runtime's
//     built-ins, which run on the call's own copy of its context) are an
//     initial segment of those asked at --no-opt, and equal to them when the
//     call completes. An optimized circuit may fail earlier (a check moved
//     up), never ask a question the unoptimized one would not ask;
//   * when the call fails at --no-opt with a failed assertion, the call fails
//     either at a statement that claims no message, or at an assertion whose
//     message is the --no-opt message or a merge "A | B" naming it
//     (`MergeChecks.joinMsg`). An optimized circuit may report a different
//     failed check only if that check also fails at --no-opt; that is not
//     checked here, so a message naming another check is reported as a failure.
//
// Usage: node test/fail-calls.mjs <examples root> <fail-calls root>
//   <examples root> holds plain/ opt/ full/ max/ lo/ fulllo/ maxlo/ (test/opt.sh),
//   <fail-calls root> noopt/ default/ o2/ o3/ lo/ o2lo/ o3lo/ (test/FailCalls.lean).

import fs from 'node:fs/promises';
import path from 'node:path';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { makeContract } from '../src/executor.mjs';
import { witnesses as callWitnesses, constructorArgs, calls, startState, addresses } from './calls.mjs';

const [exRoot, fcRoot] = process.argv.slice(2).map((p) => path.resolve(p));
const COIN_PK = '3c'.repeat(32);
let failures = 0;
let checked = 0;
const report = (ok, label, detail = '') => {
  if (!ok) failures++;
  if (!ok || process.env.FAIL_CALLS_VERBOSE) console.log(`${ok ? 'ok   ' : 'FAIL '} ${label}${detail ? '  ' + detail : ''}`);
};

const exLevels = [['noopt', 'plain'], ['default', 'opt'], ['O2', 'full'], ['O3', 'max'],
  ['ledger-opt', 'lo'], ['O2 ledger-opt', 'fulllo'], ['O3 ledger-opt', 'maxlo']];
const fcLevels = [['noopt', 'noopt'], ['default', 'default'], ['O2', 'o2'], ['O3', 'o3'],
  ['ledger-opt', 'lo'], ['O2 ledger-opt', 'o2lo'], ['O3 ledger-opt', 'o3lo']];

const extraWitnesses = {
  w1: ({ privateState }) => [privateState, 1000n],
  w2: ({ privateState }, x) => [privateState, x + 7n],
  w3: ({ privateState }, x) => [privateState, x + 1n],
};
const witnesses = { ...callWitnesses, ...extraWitnesses };

const BUILTINS = new Set(['ownPublicKey', 'createZswapInput', 'createZswapOutput']);
const show = (x) => JSON.stringify(x, (_, v) => (typeof v === 'bigint' ? v.toString() : v));

/** One call, from `state` (or the initial state): what the trace records. */
async function run(dir, name, circuit, args, state) {
  const spec = JSON.parse(await fs.readFile(path.join(dir, 'contract.json'), 'utf-8'));
  let rec = null;
  const contract = makeContract(spec, witnesses, { trace: (r) => { if (r.circuit === circuit) rec = r; } });
  const init = await contract.initialState(rt.createConstructorContext({}, COIN_PK), ...(constructorArgs[name] ?? []));
  const ctx = rt.createCircuitContext({
    circuitId: circuit, contractAddress: rt.dummyContractAddress(),
    coinPublicKeyOrZswapState: init.currentZswapLocalState.coinPublicKey,
    contractState: startState(name, state ?? init.currentContractState),
    privateState: init.currentPrivateState, time: 0 });
  let ok = true, next = state, error = '';
  try {
    const r = await (contract.circuits[circuit] ?? contract.pureCircuits?.[circuit])(ctx, ...args);
    next = r.context?.callContext?.currentQueryContext?.state ?? state;
  } catch (e) { ok = false; error = String(e?.message ?? e); }
  const asked = (rec?.steps ?? []).filter((s) => s.witness && !BUILTINS.has(s.witness.name)).map((s) => `${s.witness.name}(${s.witness.args.join(',')})`);
  const reason = rec?.failure?.reason ?? error;
  const m = /^failed assert: (.*)$/s.exec(reason);
  return { ok, asked, msg: m ? m[1] : null, reason, next };
}

const isPrefix = (a, b) => a.length <= b.length && a.every((x, i) => x === b[i]);

function compare(label, base, r) {
  checked++;
  report(r.ok === base.ok, `${label}: completes as at --no-opt`, `${r.ok} vs ${base.ok}: ${r.reason}`);
  const qOk = base.ok && r.ok ? show(r.asked) === show(base.asked) : isPrefix(r.asked, base.asked);
  report(qOk, `${label}: witness questions an initial segment of --no-opt's`,
    `[${r.asked.join(' ')}] vs [${base.asked.join(' ')}]`);
  if (!base.ok && base.msg !== null && r.msg !== null) {
    report(r.msg === base.msg || r.msg.split(' | ').includes(base.msg),
      `${label}: message names the --no-opt one`, `"${r.msg}" vs "${base.msg}"`);
  }
}

// The example contracts, with the calls of the executor tests (chained per
// contract and level, as test/run.mjs runs them). Contracts that call others
// need the simulated chain and are left out; so are calls whose arguments are
// read from compactc's module.
const states = new Map();
for (const [name, circuit, argsOf] of calls) {
  if (Object.hasOwn(addresses, name) || typeof argsOf === 'function') continue;
  const results = [];
  for (const [lvl, sub] of exLevels) {
    const key = `${name}/${sub}`;
    const r = await run(path.join(exRoot, sub, name), name, circuit, argsOf, states.get(key));
    states.set(key, r.next);
    results.push([lvl, r]);
  }
  const label = `${name}.${circuit}(${show(argsOf)})`;
  for (const [lvl, r] of results.slice(1)) compare(`${label} ${lvl}`, results[0][1], r);
}

// The contracts of test/FailCalls.lean, each call from the initial state.
const fcCalls = [
  ['fail_asked', 'h', [1000n], false],
  ['fail_asked', 'h', [5n], true],
  ['fail_asked', 'g', [1000n], false],
  ['fail_asked', 'f', [], false],
  ['fail_asked', 'k', [false, 3n], false],
  ['fail_asked', 'k', [true, 3n], true],
  ['fail_msg', 'two', [false, false], false],
  ['fail_msg', 'two', [true, false], false],
  ['fail_msg', 'two', [true, true], true],
  ['fail_msg', 'order', [200n, 200n], false],
  ['fail_msg', 'order', [1n, 200n], false],
  ['fail_msg', 'pick', [false, 1n, 2n], false],
  ['fail_msg', 'pick', [true, 1n, 2n], false],
  ['fail_msg', 'pick', [false, 2n, 2n], true],
];
for (const [name, circuit, args, shouldSucceed] of fcCalls) {
  const results = [];
  for (const [lvl, sub] of fcLevels) results.push([lvl, await run(path.join(fcRoot, sub, name), name, circuit, args)]);
  const label = `${name}.${circuit}(${show(args)})`;
  const base = results[0][1];
  checked++;
  report(base.ok === shouldSucceed, `${label} --no-opt: ${shouldSucceed ? 'completes' : 'fails'}`, base.reason);
  for (const [lvl, r] of results.slice(1)) compare(`${label} ${lvl}`, base, r);
}

console.log(failures === 0
  ? `failing and completing calls agree with --no-opt at every level (${checked} comparisons)`
  : `\n${failures} check(s) failed`);
process.exit(failures === 0 ? 0 : 1);
