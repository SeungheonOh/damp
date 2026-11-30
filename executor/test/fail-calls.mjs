// Calls at every optimization level, failing ones included, against `--no-opt`.
//
// The soundness theorems compare what a completed call leaves; this test also
// looks at calls that fail. For each call, at each level:
//   * the call completes exactly when it does at --no-opt;
//   * the questions asked (user witnesses and cross-contract calls: name and
//     argument field elements, in order; not the runtime's built-ins, which run
//     on the call's own copy of its context) are an initial segment of those
//     asked at --no-opt, and equal to them when the call completes. For a
//     contract that calls others, the runs of the callees are questions too:
//     every circuit run of every contract in the simulated chain (contract,
//     circuit, input field elements, and the questions it asks) is listed in
//     the order the runs end, and that list is compared the same way. An
//     optimized circuit may fail earlier (a check moved up), never ask a
//     question the unoptimized one would not ask;
//   * the kind of failure: when the call fails at --no-opt with a failed
//     assertion, the optimized call fails with a failed assertion whose
//     message is the --no-opt message or a merge "A | B" naming it
//     (`MergeChecks.joinMsg`), or at a check that claims no message (a range
//     check or a cast moved up); never with a refusal of the ledger. When it
//     fails at --no-opt with a refusal of the ledger, the optimized call fails
//     with a refusal or at a check (checks move up past ledger statements). An
//     optimized circuit may report a different failed check only if that check
//     also fails at --no-opt; that is not checked here, so a message naming
//     another check is reported as a failure.
//
// Usage: node test/fail-calls.mjs <examples root> <fail-calls root>
//   <examples root> holds plain/ opt/ full/ max/ lo/ fulllo/ maxlo/ (test/opt.sh),
//   <fail-calls root> noopt/ default/ o2/ o3/ lo/ o2lo/ o3lo/ (test/FailCalls.lean).

import fs from 'node:fs/promises';
import path from 'node:path';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { makeContract, contractModule } from '../src/executor.mjs';
import { witnesses as callWitnesses, constructorArgs, calls, startState, addresses, strangers } from './calls.mjs';
import { World, expectedVkOf } from './world.mjs';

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
  peek: ({ privateState }, x) => [privateState, x + 1n],
  wA: ({ privateState }) => [privateState, 7n],
  wB: ({ privateState }) => [privateState, 9n],
  wC: ({ privateState }, x) => [privateState, x],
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
  return { ok, asked, msg: m ? m[1] : null, kind: kindOf(reason), reason, next };
}

/** The kind of a failure: a failed assertion, a refusal of the ledger, another check. */
const kindOf = (reason) => (/^failed assert: /.test(reason) ? 'assert' : /^ledger refused: /.test(reason) ? 'ledger' : 'check');

const isPrefix = (a, b) => a.length <= b.length && a.every((x, i) => x === b[i]);

function compare(label, base, r) {
  checked++;
  report(r.ok === base.ok, `${label}: completes as at --no-opt`, `${r.ok} vs ${base.ok}: ${r.reason}`);
  const qOk = base.ok && r.ok ? show(r.asked) === show(base.asked) : isPrefix(r.asked, base.asked);
  report(qOk, `${label}: witness questions an initial segment of --no-opt's`,
    `[${r.asked.join(' ')}] vs [${base.asked.join(' ')}]`);
  if (!base.ok && !r.ok) {
    const kindOk = base.kind === 'assert' ? r.kind !== 'ledger' : base.kind === 'ledger' ? true : r.kind !== 'ledger';
    report(kindOk, `${label}: fails as --no-opt does (${base.kind})`, `${r.reason} vs ${base.reason}`);
  }
  if (!base.ok && base.msg !== null && r.msg !== null) {
    report(r.msg === base.msg || r.msg.split(' | ').includes(base.msg),
      `${label}: message names the --no-opt one`, `"${r.msg}" vs "${base.msg}"`);
  }
}

// ---------------------------------------------------------------- calls in a simulated chain
//
// Contracts that call others run in a simulated chain (world.mjs, stand-in
// verifier keys), one chain per level. Every circuit run of every contract is
// traced; the questions of a call are the runs of its callees (in the order
// they end: contract, circuit, inputs, and the user's witnesses each asks) and
// the entry circuit's own questions.

/** A chain at one level: every contract of `names` (name -> address) deployed from `dir`. */
async function chain(dir, names, log) {
  const world = new World({ standInKeys: true });
  const impl = {};
  for (const [name, address] of Object.entries(names)) {
    const spec = JSON.parse(await fs.readFile(path.join(dir, name, 'contract.json'), 'utf-8'));
    const keys = Object.fromEntries(spec.circuits.filter((k) => k.proof).map((k) => [k.name, new TextEncoder().encode(`${name}.${k.name}`)]));
    const trace = (rec) => log.push({ name, rec });
    const mod = contractModule(spec, expectedVkOf(keys), { trace });
    const contract = new mod.Contract(witnesses);
    const init = await contract.initialState(rt.createConstructorContext({}, COIN_PK), ...(constructorArgs[name] ?? []));
    world.deploy(address, name, init.currentContractState.data, keys, mod);
    impl[name] = { contract, init };
  }
  for (const s of Object.values(strangers)) {
    if (!s.like || !impl[s.like]) continue;
    const base = world.contracts.get(names[s.like]);
    world.deploy(s.address, s.like, base.data, s.keys ? s.keys(base.keys) : base.keys,
      s.bound ? (s.wrap ? s.wrap(base.module) : base.module) : undefined);
  }
  return { world, impl };
}

/** One call in a chain: the questions (callee runs included) and how it ends. */
async function chainRun(C, log, names, name, circuit, args) {
  log.length = 0;
  const { contract, init } = C.impl[name];
  const ctx = C.world.context(names[name], circuit, init.currentPrivateState, COIN_PK);
  let ok = true, error = '';
  try {
    const r = await contract.circuits[circuit](ctx, ...args);
    C.world.commit(r);
  } catch (e) { ok = false; error = String(e?.message ?? e); }
  const userAsks = (rec) => (rec.steps ?? []).filter((s) => s.witness && !BUILTINS.has(s.witness.name))
    .map((s) => `${s.witness.name}(${s.witness.args.join(',')})`);
  const entry = log.length > 0 && log[log.length - 1].name === name && log[log.length - 1].rec.circuit === circuit
    ? log[log.length - 1] : null;
  const runs = log.filter((x) => x !== entry)
    .map(({ name: n, rec }) => `${n}.${rec.circuit}(${(rec.inputs ?? []).join(',')})[${userAsks(rec).join(' ')}]${rec.failure ? '!' : ''}`);
  const reason = entry?.rec.failure?.reason ?? error;
  const m = /^failed assert: (.*)$/s.exec(reason);
  return { ok, asked: [...runs, ...(entry ? userAsks(entry.rec) : [])], runs, msg: m ? m[1] : null, kind: kindOf(reason), reason };
}

/** Compare a chain call: the callee runs and the entry's questions, against --no-opt. */
function compareChain(label, base, r) {
  compare(label, base, r);
  const rOk = base.ok && r.ok ? show(r.runs) === show(base.runs) : isPrefix(r.runs, base.runs);
  checked++;
  report(rOk, `${label}: callee runs an initial segment of --no-opt's`, `[${r.runs.join(' ')}] vs [${base.runs.join(' ')}]`);
}

// The example contracts, with the calls of the executor tests (chained per
// contract and level, as test/run.mjs runs them). Contracts in the simulated
// chain (`addresses`) are called there, below.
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

{
  const chains = [];
  for (const [lvl, sub] of exLevels) {
    const log = [];
    chains.push([lvl, await chain(path.join(exRoot, sub), addresses, log), log]);
  }
  for (const [name, circuit, argsOf] of calls) {
    if (!Object.hasOwn(addresses, name)) continue;
    const args = typeof argsOf === 'function' ? argsOf('damp') : argsOf;
    const results = [];
    for (const [lvl, C, log] of chains) results.push([lvl, await chainRun(C, log, addresses, name, circuit, args)]);
    const label = `${name}.${circuit}(${show(args)}) [chain]`;
    for (const [lvl, r] of results.slice(1)) compareChain(`${label} ${lvl}`, results[0][1], r);
  }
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
  ['fail_il2', 'h1', [false, 1000n], false],
  ['fail_il2', 'h1', [true, 5n], true],
  ['fail_il2', 'h2', [false, 5n], false],
  ['fail_il2', 'h2', [true, 0n], true],
  ['fail_il2', 'h3', [false, 5n, 1n], false],
  ['fail_il2', 'h3', [false, 5n, 0n], true],
  ['fail_il2', 'ok', [false, 5n], true],
  ['fail_il2', 'ok', [true, 5n], true],
  // `wA` gives 7, `wC` its argument: the first branch computes 7 - x and hashes it in a byte
  ['fail_il3', 'sub', [false, 5n], true],
  ['fail_il3', 'sub', [true, 5n], true],
  ['fail_il3', 'sub', [true, 9n], false],                // 7 - 9
  ['fail_il3', 'sub', [true, 1000n], false],             // `wC`'s result out of its range
  ['fail_il3', 'sub', [false, 1000n], true],             // nothing of the first branch fails
  ['fail_il3', 'subTwo', [false, 5n], true],
  ['fail_il3', 'subTwo', [true, 5n], true],
  ['fail_il3', 'subTwo', [true, 9n], false],
  ['fail_il3', 'subTwo', [false, 1000n], true],
  ['fail_il3', 'either', [false, 5n], true],
  ['fail_il3', 'either', [true, 7n], true],
  ['fail_il3', 'either', [true, 9n], false],
  ['fail_il3', 'either', [false, 1000n], true],
  // near misses: with the first branch not taken its hash is of the argument and fails on
  // 1000, before `wB` is asked
  ['fail_il3', 'mix', [false, 1000n], false],
  ['fail_il3', 'mix', [false, 5n], true],
  ['fail_il3', 'mix', [true, 7n], true],
  ['fail_il3', 'mix', [true, 5n], true],
  ['fail_il3', 'alt', [false, 1000n], false],
  ['fail_il3', 'alt', [false, 5n], true],
  ['fail_il3', 'alt', [true, 5n], true],
  ['fail_mint', 'm', [2n ** 63n, 3n], false],
  ['fail_mint', 'm', [5n, 3n], true],
  ['fail_mint', 'bw', [false], false],
  ['fail_mint', 'dr', [0n], false],
  ['fail_mint', 'dr', [1n], false],
  ['fail_more', 'reset', [3n], false],
  ['fail_more', 'store', [3n], true],
  ['fail_more', 'store', [4n], false],
  ['fail_more', 'maps', [3n], false],
  ['fail_more', 'comp', [true, 3n], true],
  ['fail_more', 'comp', [false, 4n], false],
  ['fail_more', 'never', [true, 3n], false],
  ['fail_more', 'self', [3n], false],
  ['fail_more', 'dup', [3n], false],
  ['fail_more', 'mapc', [3n], false],                    // the map has no entry 1: refused
  ['fail_more', 'mapc', [4n], false],
  ['fail_more', 'mints', [2n ** 63n, 3n], false],
  ['fail_more', 'mints', [5n, 3n], true],
  ['fail_more', 'claims', [3n], false],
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

// The cross-contract callers of test/FailCalls.lean: `fail_via` calls `fail_callee`.
{
  const fcNames = { fail_callee: 'c0'.repeat(32), fail_via: 'c1'.repeat(32) };
  const callee = { bytes: rt.encodeContractAddress(fcNames.fail_callee) };
  const viaCalls = [
    ['via', [callee, 3n], false], ['viaIf', [true, callee, 3n], false], ['viaIf', [false, callee, 3n], true],
    ['viaReq', [callee, 3n], false], ['viaReq', [callee, 4n], false],
    ['viaCast', [callee, 1000n], false], ['viaCast', [callee, 3n], true],
    ['viaRequire', [callee, 5n], false], ['viaRequire', [callee, 0n], true],
    ['viaMerge', [callee, 3n], false], ['viaStore', [callee, 3n], false],
    ['usr', [3n], false], ['usrIf', [true, 3n], false], ['usrIf', [false, 3n], true], ['usrIf', [true, 4n], false],
    ['both', [true, 3n], false], ['both', [false, 3n], false], ['reads', [3n], false],
    ['pick', [true, callee, 3n], false], ['pick', [false, callee, 3n], false],
  ];
  for (const [circuit, args, shouldSucceed] of viaCalls) {
    const results = [];
    for (const [lvl, sub] of fcLevels) {
      const log = [];
      const C = await chain(path.join(fcRoot, sub), fcNames, log);
      results.push([lvl, await chainRun(C, log, fcNames, 'fail_via', circuit, args)]);
    }
    const label = `fail_via.${circuit}(${show(args.map((a) => (a?.bytes ? 'fail_callee' : a)))})`;
    const base = results[0][1];
    checked++;
    report(base.ok === shouldSucceed, `${label} --no-opt: ${shouldSucceed ? 'completes' : 'fails'}`, base.reason);
    for (const [lvl, r] of results.slice(1)) compareChain(`${label} ${lvl}`, base, r);
  }
}

console.log(failures === 0
  ? `failing and completing calls agree with --no-opt at every level (${checked} comparisons)`
  : `\n${failures} check(s) failed`);
process.exit(failures === 0 ? 0 : 1);
