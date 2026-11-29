// Shared helpers of the typed-IR tests (typed-ops.mjs, typed-contract.mjs).
//
//   * `checkAll(circuits)`: Midnight's real ZKIR checker (`check` of
//     @midnightntwrk/zkir-v3 3.2.1, run by semantics-check.mjs in a child
//     process that may die on a wasm panic) on synthetic .zkir circuits and
//     their preimages; one { ok, error, crashed } per circuit.
//   * `imm`, `atom`: the .zkir spelling of immediates and alignment atoms.
//   * `report`, `done`: one line per check, a summary line, the exit code.
//   * `writeVectors(dir, circuits, results)`: the circuits, their preimages and
//     the real verdicts as vectors for the Lean evaluator
//     (`damp-semantics-test`, Test/Semantics.lean).

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { serializePreimage } from './preimage.mjs';

const here = path.dirname(fileURLToPath(import.meta.url));
export const P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;

let passed = 0, failed = 0;
export function report(ok, label, detail = '') {
  if (ok) passed++; else failed++;
  if (!ok || process.env.VERBOSE) console.log(`${ok ? 'ok   ' : 'FAIL '} ${label}${detail ? '  ' + detail : ''}`);
}
export function done(name) {
  console.log(`${name}: ${passed} passed, ${failed} failed`);
  process.exit(failed === 0 ? 0 : 1);
}

/** A .zkir immediate: minimal little-endian hex of the field element. */
export const imm = (x) => {
  const v = ((BigInt(x) % P) + P) % P;
  let h = '';
  for (let y = v; ; y >>= 8n) { h += (y & 0xffn).toString(16).padStart(2, '0'); if (y < 256n) break; }
  return '0x' + h;
};

/** A .zkir alignment atom from the IR's form. */
export const atom = (a) => ({ tag: 'atom', value: a.kind === 'bytes' ? { tag: 'bytes', length: a.length } : { tag: a.kind } });

/** The .zkir text of a circuit `{ inputs: [{name, type}], outputs, instructions, comm }`. */
const zkirText = (c) => JSON.stringify({
  version: { major: 3, minor: 1 }, do_communications_commitment: !!c.comm,
  inputs: c.inputs, outputs: c.outputs ?? [], instructions: c.instructions,
});

/**
 * Run the real checker on circuits `{ inputs: [{name, type}], outputs, instructions,
 * comm, pre: { inputs, priv?, ptIn?, ptOut?, commitment? } }`.
 */
export function checkAll(circuits) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'damp-typed-'));
  const jobs = circuits.map((c, i) => {
    const zkir = path.join(dir, `c${i}.zkir`);
    fs.writeFileSync(zkir, zkirText(c));
    const pre = {
      inputs: c.pre.inputs, privateTranscript: c.pre.priv ?? [], publicTranscriptInputs: c.pre.ptIn ?? [],
      publicTranscriptOutputs: c.pre.ptOut ?? [], bindingInput: c.pre.binding ?? 0n, commitment: c.pre.commitment ?? null,
      keyLocation: c.pre.key ?? `c${i}`,
    };
    return { zkir, preimage: Buffer.from(serializePreimage(pre)).toString('hex') };
  });
  const jobsFile = path.join(dir, 'jobs.json');
  fs.writeFileSync(jobsFile, JSON.stringify(jobs));
  const results = new Array(jobs.length);
  let start = 0;
  while (start < jobs.length) {
    const r = spawnSync(process.execPath, [path.join(here, 'semantics-check.mjs'), jobsFile, String(start)], { maxBuffer: 1 << 30, encoding: 'utf-8' });
    let last = start - 1;
    for (const line of r.stdout.split('\n')) { if (!line) continue; const res = JSON.parse(line); results[res.i] = res; last = res.i; }
    if (last === jobs.length - 1) break;
    results[last + 1] = { i: last + 1, ok: false, error: 'crashed (wasm panic)', crashed: true };
    start = last + 2;
  }
  fs.rmSync(dir, { recursive: true, force: true });
  return results;
}

/**
 * Write circuits (as given to `checkAll`), their preimages and the checker's
 * verdicts to `dir` as `vectors.json` and one .zkir each, in the format
 * `damp-semantics-test` reads. The verdict of a rejection is the bare `reject`:
 * the Lean evaluator must reject too, whatever it names as the reason.
 */
export function writeVectors(dir, circuits, results, names) {
  fs.mkdirSync(dir, { recursive: true });
  const strs = (xs) => (xs ?? []).map(String);
  const vectors = circuits.map((c, i) => {
    const zkir = path.resolve(dir, `c${i}.zkir`);
    fs.writeFileSync(zkir, zkirText(c));
    const r = results[i];
    return {
      id: `typed-${i}`, group: 'typed', kind: names[i], zkir,
      inputs: strs(c.pre.inputs), priv: strs(c.pre.priv), ptOut: strs(c.pre.ptOut), ptIn: strs(c.pre.ptIn), commitment: null,
      real: { ok: r.ok, reason: r.ok ? 'accept' : 'reject', error: r.error ?? null, skips: r.skips ?? null },
    };
  });
  fs.writeFileSync(path.join(dir, 'vectors.json'), JSON.stringify({ vectors, crypto: {}, reader: [] }));
}
