// The JS API boundary: every value a caller hands a contract (circuit and constructor arguments)
// and every value a witness returns, well-typed and ill-typed, through the executor (Damp's
// contract.json) and through compactc's generated module for the same contract. The two must
// agree on accept/refuse for every case (and on the result when both accept), and each case
// must come out as the table expects. An ill-typed value is refused by both before the circuit
// runs: compactc with its `type error: …` CompactError, the executor with its own (`type error:
// argument k (name): expected value of type … but received …`).
//   node test/arg-types.mjs <test/oracle.sh output dir>        (VERBOSE=1 prints every case)
//
// The audit's 28 API cases (audit3/typed AUDIT.md table 4 and api-probe.mjs) are the rows
// marked [audit]; 7 of them were accepted by the executor before it checked argument types.
import fs from 'node:fs';
import path from 'node:path';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { makeContract } from '../src/executor.mjs';
import { toJson } from '../harness/json.mjs';
import { witnesses as nativeWitnesses, constructorArgs, startState } from './calls.mjs';
import { cryptoWitnesses } from './crypto-calls.mjs';

const OUT = path.resolve(process.argv[2]);
const COIN_PK = '3c'.repeat(32);
const show = (x) => toJson(x, 0);
const flat = (v) => (Array.isArray(v) ? v.flatMap(flat) : [v]);

// ---------------------------------------------------------------- values
const P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
const { SECP256K1_SCALAR_MODULUS: KN, SECP256K1_BASE_MODULUS: KP, CURVE25519_SCALAR_MODULUS: CL, CURVE25519_BASE_MODULUS: CP, JUBJUB_SCALAR_MODULUS: JR } = rt;
const bytes = (n, seed = 1) => Uint8Array.from({ length: n }, (_, i) => (i * 37 + seed * 11 + 1) & 0xff);
const admin = new Uint8Array(32); admin.set(new TextEncoder().encode('admin'));
const J = rt.ecMulGenerator(5n), J2 = rt.ecMulGenerator(11n);
const K = rt.secp256k1MulGenerator(3n), K2 = rt.secp256k1MulGenerator(10n);
const R = rt.secp256r1MulGenerator(3n);
const C = rt.curve25519MulGenerator(3n), C2 = rt.curve25519MulGenerator(10n);
const KI = { x: 0n, y: 0n, identity: true };
const msg = { a: 1n, b: true, n: 99n, d: bytes(40), k: 5n, p: J };
const mixed = { a: 5n, b: true, p: J, k: 77n };
const vec3 = new rt.CompactTypeVector(3, rt.CompactTypeField);
const JPK = rt.jubjubSchnorrVerifyingKey(123456789n);
const schnorr3 = rt.jubjubSchnorrSign(vec3, [1n, 2n, 3n], 123456789n);
const ed = { sig: { r: C2, s: 9n }, A: C };
const k1sig = { r: 5n, s: 7n };
const shared = () => new Uint8Array(new SharedArrayBuffer(32));
const sub32 = () => bytes(40).subarray(4, 36);
const pk = { bytes: bytes(32, 3) };
const toKey = { is_left: true, left: pk, right: { bytes: new Uint8Array(32) } };

// ---------------------------------------------------------------- the table
// [contract, circuit ('constructor' for one), args, expected 'ok' | 'refused', witness overrides?, label?]
// 'ok': both run it (results must be equal); 'refused': both refuse it.
const ok = 'ok', no = 'refused';
const CASES = [
  // ---- the audit's 28 cases (AUDIT.md table 4; 7 were accepted by the executor before)
  ['jubjub', 'jMul', [J, 5], no, {}, '[audit] number scalar'],
  ['jubjub', 'jMul', [J, '5'], no, {}, '[audit] string scalar'],
  ['jubjub', 'jNeg', [{ ...J, z: 1n }], ok, {}, '[audit] point extra field'],
  ['jubjub', 'jNeg', [{ x: 0, y: 1 }], no, {}, '[audit] point number coords'],
  ['jubjub', 'jNeg', [], no, {}, '[audit] missing arg'],
  ['jubjub', 'jNeg', [J, J], no, {}, '[audit] extra arg'],
  ['jubjub', 'jX', [{ x: -1n, y: 1n }], no, {}, '[audit] negative field'],
  ['jubjub', 'verifyArg', [[1n, 2n], schnorr3, JPK], no, {}, '[audit] vector length 2'],
  ['jubjub', 'verifyArg', [[1n, 2n, 3n], { announcement: J }, JPK], no, {}, '[audit] sig missing response'],
  ['secp256k1', 'kAdd', [{ ...K, identity: 'false' }, K], no, {}, '[audit] identity as string'],
  ['secp256k1', 'kX', [{ x: K.x, y: K.y }], no, {}, '[audit] identity missing'],
  ['secp256k1', 'bytesToScalar', [new Uint8Array(31)], no, {}, '[audit] bytes 31 (F1)'],
  ['secp256k1', 'bytesToScalar', [new Uint8Array(33)], no, {}, '[audit] bytes 33'],
  ['secp256k1', 'bytesToScalar', [Array.from(new Uint8Array(32))], no, {}, '[audit] bytes as array (F1)'],
  ['secp256k1', 'bytesToScalar', [Buffer.alloc(32, 1)], ok, {}, '[audit] Buffer 32'],
  ['secp256k1', 'baseNeg', [7], no, {}, '[audit] number base'],
  ['secp256k1', 'scalarAdd', [true, 1n], no, {}, '[audit] bool for scalar'],
  ['secp256k1', 'verifyArg', [bytes(32), { ...k1sig, v: 27n }, K], ok, {}, '[audit] sig extra field'],
  ['secp256k1', 'scalarAdd', [new Uint8Array(32), 1n], no, {}, '[audit] Uint8Array for scalar'],
  ['ed25519', 'cX', [{ ...C, identity: false }], ok, {}, '[audit] point with identity field'],
  ['ed25519', 'verifyArg', [bytes(4), ed.sig, ed.A], no, {}, '[audit] bytes 4 msg (F1)'],
  ['ed25519', 'bytes64ToScalar', [new Uint8Array(63)], no, {}, '[audit] bytes64 len 63 (F1)'],
  ['zkir_full', 'build', [bytes(4), 200], no, {}, '[audit] Uint<8> as number (F1)'],
  ['zkir_full', 'build', [bytes(4), -1n], no, {}, '[audit] Uint<8> negative'],
  ['zkir_full', 'fromVec', [[1, 2, 3, 4]], no, {}, '[audit] Vector elem number (F1)'],
  ['zkir_full', 'eqMixed', [{ a: 5n, b: true, p: J }, mixed], no, {}, '[audit] Mixed missing field'],
  ['zkir_full', 'eqMixed', [{ ...mixed, z: 0n }, mixed], ok, {}, '[audit] Mixed extra field'],
  ['zkir_full', 'selMixed', [1, mixed, mixed], no, {}, '[audit] Boolean as 1 (F1)'],

  // ---- api-probe.mjs's further cases
  ['secp256k1', 'bytesToScalar', [Uint8Array.from({ length: 31 }, (_, i) => i + 1)], no, {}, 'Bytes<32> given 31 bytes'],
  ['secp256k1', 'bytesToScalar', [Array.from({ length: 32 }, () => 300)], no],
  ['secp256k1', 'bytesToScalar', [Array.from({ length: 32 }, () => -1)], no],
  ['secp256k1', 'bytesToScalar', [Array.from({ length: 32 }, () => 1.5)], no],
  ['secp256k1', 'bytesToScalar', ['0102'], no, {}, 'Bytes<32> given a string'],
  ['secp256k1', 'bytesToScalar', ['01'.repeat(32)], no, {}, 'Bytes<32> given a 32-char string'],
  ['zkir_full', 'build', [bytes(4), 256], no],
  ['zkir_full', 'build', [bytes(4), 1.5], no],
  ['zkir_full', 'fromVec', [[1, 2, 3, 400]], no],
  ['zkir_full', 'selMixed', [0, mixed, mixed], no],
  ['zkir_full', 'selMixed', ['yes', mixed, mixed], no],
  ['zkir_full', 'selMixed', [true, { ...mixed, b: 1 }, mixed], no, {}, 'struct Boolean field as 1'],
  ['zkir_full', 'selMixed', [true, { ...mixed, a: 5 }, mixed], no, {}, 'struct Field field as number'],
  ['zkir_full', 'eqBytes', [new Uint8Array(32), new Uint8Array(33)], no],
  ['crypto_hashes', 'keccakBytes32', [new Uint8Array(31)], no, {}, 'keccak of 31 bytes for Bytes<32>'],
  ['crypto_hashes', 'keccakBytes32', [new Uint8Array(40)], no],
  ['crypto_hashes', 'keccakField', [5], no, {}, 'Field as number'],

  // ---- Field
  ['crypto_hashes', 'keccakField', [0n], ok],
  ['crypto_hashes', 'keccakField', [P - 1n], ok, {}, 'Field max'],
  ['crypto_hashes', 'keccakField', [P], no, {}, 'Field = modulus'],
  ['crypto_hashes', 'keccakField', [-1n], no],
  ['crypto_hashes', 'keccakField', ['5'], no],
  ['crypto_hashes', 'keccakField', [null], no],
  ['crypto_hashes', 'keccakField', [undefined], no],
  ['crypto_hashes', 'keccakField', [true], no],
  ['crypto_hashes', 'keccakField', [{ value: 5n }], no],
  ['crypto_hashes', 'upgrade', [P - 1n], ok],
  // ---- Uint<n>
  ['counter', 'bump', [12n, true, false], ok],
  ['counter', 'bump', [65535n, true, false], no, {}, 'Uint<16> max: well-typed, refused by an assertion in the body'],
  ['counter', 'bump', [65536n, true, false], no, {}, 'Uint<16> max + 1'],
  ['counter', 'bump', [12, true, false], no, {}, 'Uint<16> as number'],
  ['counter', 'bump', [-0n, true, false], ok, {}, 'Uint -0n is 0n'],
  ['counter', 'arith', [4n, 4n, 100n], ok],
  ['counter', 'arith', [4n, 256n, 100n], no],
  ['counter', 'arith', [4n, 4n, P], no],
  // ---- Boolean
  ['counter', 'bump', [12n, 1, false], no],
  ['counter', 'bump', [12n, true, 'false'], no],
  ['counter', 'bump', [12n, true, null], no],
  ['counter', 'bump', [12n, true, new Boolean(false)], no, {}, 'Boolean object'],
  ['step', 'step', [5n, true, 42n], ok],
  ['step', 'step', [5n, 0, 42n], no],
  // ---- Bytes<n>
  ['bytes', 'claim', [admin, bytes(8, 3), true], ok],
  ['bytes', 'claim', [Buffer.from(admin), bytes(8, 3), true], ok, {}, 'Buffer for Bytes<32>'],
  ['bytes', 'claim', [admin, Buffer.from(bytes(8, 3)), true], ok, {}, 'small (pooled) Buffer for Bytes<8>'],
  ['bytes', 'claim', [admin, bytes(7), true], no],
  ['bytes', 'claim', [admin, bytes(9), true], no],
  ['bytes', 'claim', [admin, Array.from(bytes(8)), true], no],
  ['bytes', 'claim', [admin, new Uint8ClampedArray(8), true], no, {}, 'Uint8ClampedArray (passes compactc\'s type check, refused by its runtime)'],
  ['bytes', 'claim', [admin, new Int8Array(8), true], no, {}, 'Int8Array (likewise)'],
  ['bytes', 'claim', [new Int8Array(32), bytes(8), true], no],
  ['bytes', 'claim', [admin, new Uint16Array(8), true], no],
  ['bytes', 'claim', [admin, new DataView(new ArrayBuffer(8)), true], no],
  ['bytes', 'claim', [admin, new ArrayBuffer(8), true], no],
  ['bytes', 'claim', [shared(), bytes(8), true], no, {}, 'Uint8Array over a SharedArrayBuffer'],
  ['bytes', 'store', [bytes(64, 9), 12345n], ok],
  ['bytes', 'store', [bytes(64, 9).subarray(0, 63), 12345n], no],
  ['secp256k1', 'bytesToScalar', [sub32()], ok, {}, 'Bytes<32> as a subarray of a larger buffer'],
  ['crypto_hashes', 'keccakBytes100', [bytes(100)], ok],
  ['crypto_hashes', 'keccakBytes100', [bytes(99)], no],
  ['zkir_full', 'everyType', [J, 5n, K, 6n, 7n, R, 8n, 9n, C, 10n, 11n, bytes(64)], ok],
  ['zkir_full', 'everyType', [J, 5n, K, 6n, 7n, R, 8n, 9n, C, 10n, 11n, bytes(63)], no],
  ['zkir_full', 'everyType', [J, 5n, K, 6n, 7n, R, 8n, 9n, C, 10n, 11n, Array.from(bytes(64))], no],
  // ---- enums
  ['extras', 'advance', [0, bytes(32, 1), { is_some: true, value: 500n }, 42n], ok],
  ['extras', 'advance', [3, bytes(32, 1), { is_some: true, value: 500n }, 42n], no, {}, 'enum out of range'],
  ['extras', 'advance', [-1, bytes(32, 1), { is_some: true, value: 500n }, 42n], no],
  ['extras', 'advance', [0n, bytes(32, 1), { is_some: true, value: 500n }, 42n], no, {}, 'enum as bigint'],
  ['extras', 'advance', ['0', bytes(32, 1), { is_some: true, value: 500n }, 42n], no],
  ['extras', 'advance', [NaN, bytes(32, 1), { is_some: true, value: 500n }, 42n], no],
  // ---- Maybe
  ['extras', 'advance', [0, bytes(32, 1), { is_some: false, value: 0n }, 42n], ok, {}, 'Maybe none (body asserts)'],
  ['extras', 'advance', [0, bytes(32, 1), { is_some: 1, value: 500n }, 42n], no],
  ['extras', 'advance', [0, bytes(32, 1), { is_some: true }, 42n], no, {}, 'Maybe without value'],
  ['extras', 'advance', [0, bytes(32, 1), { is_some: true, value: 500 }, 42n], no],
  ['extras', 'advance', [0, bytes(32, 1), { is_some: true, value: 65536n }, 42n], no],
  ['extras', 'advance', [0, bytes(32, 1), null, 42n], no],
  ['extras', 'advance', [0, bytes(32, 1), [true, 500n], 42n], no],
  ['extras', 'advance', [0, bytes(32, 1), { is_some: true, value: 500n, extra: 1 }, 42n], ok],
  // ---- Either and struct of Bytes (tokens)
  ['tokens', 'mintTo', [7n, bytes(32, 3), toKey], ok],
  ['tokens', 'mintTo', [7n, bytes(32, 3), { ...toKey, is_left: 'true' }], no],
  ['tokens', 'mintTo', [7n, bytes(32, 3), { is_left: true, left: pk }], no, {}, 'Either without right'],
  ['tokens', 'mintTo', [7n, bytes(32, 3), { ...toKey, left: { bytes: bytes(31) } }], no, {}, 'Either: struct field Bytes<32> short'],
  ['tokens', 'mintTo', [7n, bytes(32, 3), { ...toKey, right: bytes(32) }], no, {}, 'Either: struct given as Uint8Array'],
  ['tokens', 'mint', [100n, bytes(32, 1), pk], ok],
  ['tokens', 'mint', [100n, bytes(32, 1), { bytes: Array.from(bytes(32)) }], no],
  ['tokens', 'mint', [1n << 64n, bytes(32, 1), pk], no, {}, 'Uint<64> max + 1'],
  // ---- structs, vectors (native)
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3n], true, true], ok],
  ['shapes', 'move', [{ x: 5n, y: 256n }, [1n, 2n, 3n], true, true], no],
  ['shapes', 'move', [{ x: 5n, y: 2 }, [1n, 2n, 3n], true, true], no],
  ['shapes', 'move', [{ x: 5n }, [1n, 2n, 3n], true, true], no],
  ['shapes', 'move', [[5n, 2n], [1n, 2n, 3n], true, true], no, {}, 'struct given as an array'],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n], true, true], no],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3n, 4n], true, true], no],
  ['shapes', 'move', [{ x: 5n, y: 2n }, Uint8Array.of(1, 2, 3), true, true], no, {}, 'Vector<3, Uint<8>> given a Uint8Array'],
  ['shapes', 'move', [{ x: 5n, y: 2n }, { 0: 1n, 1: 2n, 2: 3n, length: 3 }, true, true], no, {}, 'array-like object for a vector'],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3], true, true], no],
  ['loops', 'tally', [[1n, 2n, 3n, 4n], [true, false, true, true], 3n], ok],
  ['loops', 'tally', [[1n, 2n, 3n, 4n], [true, false, true, 1], 3n], no],
  ['loops', 'tally', [[1n, 2n, 3n, P], [true, false, true, true], 3n], no],
  ['structures', 'tick', [5n, 10n, false], ok],
  ['structures', 'tick', [5n, 1n << 64n, false], no],
  // ---- curve and foreign-field types
  ['jubjub', 'jAdd', [J, J2], ok],
  ['jubjub', 'jAdd', [J, { x: J2.x }], no],
  ['jubjub', 'jAdd', [J, null], no],
  ['jubjub', 'jAdd', [J, [J2.x, J2.y]], no],
  ['jubjub', 'jAdd', [J, { x: J2.x, y: P }], no],
  ['jubjub', 'jMul', [J, JR - 1n], ok],
  ['jubjub', 'jMul', [J, JR], no],
  ['jubjub', 'jConstruct', [J.x, J.y], ok],
  ['jubjub', 'jConstruct', [Number(5), J.y], no],
  ['jubjub', 'verifyArg', [[1n, 2n, 3n], schnorr3, JPK], ok],
  ['jubjub', 'verifyArg', [[1n, 2n, 3], schnorr3, JPK], no],
  ['jubjub', 'verifyArg', [[1n, 2n, 3n], { ...schnorr3, response: Number(schnorr3.response % 1000n) }, JPK], no],
  ['secp256k1', 'kAdd', [K, K2], ok],
  ['secp256k1', 'kAdd', [KI, K], ok, {}, 'identity'],
  ['secp256k1', 'kAdd', [{ ...KI, x: KP }, K], no, {}, 'identity with x = p'],
  ['secp256k1', 'kAdd', [{ ...K, identity: 0 }, K], no],
  ['secp256k1', 'kAdd', [{ ...K, x: Number(1) }, K], no],
  ['secp256k1', 'kMul', [K, KN - 1n], ok],
  ['secp256k1', 'kMul', [K, KN], no],
  ['secp256k1', 'kMul', [K, -1n], no],
  ['secp256k1', 'baseNeg', [KP - 1n], ok],
  ['secp256k1', 'baseNeg', [KP], no],
  ['secp256k1', 'verifyArg', [bytes(32), { r: 5, s: 7n }, K], no],
  ['secp256k1', 'verifyArg', [bytes(32), { r: 5n }, K], no],
  ['secp256k1', 'verifyArg', [bytes(31), k1sig, K], no],
  ['secp256r1', 'rAdd', [R, R], ok],
  ['secp256r1', 'rAdd', [R, { x: R.x, y: R.y }], no],
  ['secp256r1', 'baseAll', [3n, 4], no],
  ['ed25519', 'cAdd', [C, C2], ok],
  ['ed25519', 'cAdd', [C, { x: C2.x, y: Number(1) }], no],
  ['ed25519', 'cMul', [C, CL - 1n], ok],
  ['ed25519', 'cMul', [C, CL], no],
  ['ed25519', 'cMul', [C, 2], no],
  ['ed25519', 'verifyArg', [bytes(5), ed.sig, ed.A], ok],
  ['ed25519', 'verifyArg', [bytes(5), { r: ed.sig.r, s: CL }, ed.A], no],
  ['ed25519', 'verifyArg', [bytes(5), { ...ed.sig, r: { x: C2.x, y: CP } }, ed.A], no],
  ['ed25519', 'verifyArg', [Array.from(bytes(5)), ed.sig, ed.A], no],
  ['crypto_hashes', 'keccakStruct', [msg], ok],
  ['crypto_hashes', 'keccakStruct', [{ ...msg, d: bytes(39) }], no, {}, 'nested Bytes<40> short'],
  ['crypto_hashes', 'keccakStruct', [{ ...msg, n: 99 }], no],
  ['crypto_hashes', 'keccakStruct', [{ ...msg, n: 1n << 64n }], no],
  ['crypto_hashes', 'keccakStruct', [{ ...msg, k: KN }], no],
  ['crypto_hashes', 'keccakStruct', [{ ...msg, p: { x: 1, y: 2 } }], no],
  ['crypto_hashes', 'keccakStruct', [{ ...msg, p: undefined }], no],
  ['crypto_hashes', 'keccakVecU8', [[1n, 2n, 3n, 4n]], ok],
  ['crypto_hashes', 'keccakVecU8', [[1n, 2n, 3n, 256n]], no],
  ['crypto_hashes', 'keccakVecU8', [Uint8Array.of(1, 2, 3, 4)], no],
  ['zkir_full', 'setTagged', [{ tag: 9n, p: J2 }], ok],
  ['zkir_full', 'setTagged', [{ tag: 9, p: J2 }], no],
  ['zkir_full', 'setTagged', [{ tag: 9n, p: { x: J2.x, y: -1n } }], no],
  ['zkir_full', 'mapInsert', [5n, C], ok],
  ['zkir_full', 'mapInsert', [5, C], no],
  ['zkir_full', 'witnessArgs', [K, mixed], ok],
  ['zkir_full', 'witnessArgs', [K, { ...mixed, k: KN }], no],

  // ---- constructor arguments (vault: Bytes<32>, Uint<32>)
  ['vault', 'constructor', constructorArgs.vault, ok],
  ['vault', 'constructor', [constructorArgs.vault[0], 1n << 32n], no],
  ['vault', 'constructor', [constructorArgs.vault[0], 40], no],
  ['vault', 'constructor', [constructorArgs.vault[0].subarray(0, 31), 40n], no],
  ['vault', 'constructor', [Array.from(constructorArgs.vault[0]), 40n], no],
  ['vault', 'constructor', [constructorArgs.vault[0]], no, {}, 'constructor missing argument'],
  ['vault', 'constructor', [...constructorArgs.vault, 1n], no, {}, 'constructor extra argument'],

  // ---- witness results
  ['step', 'step', [5n, true, 42n], ok, { hint: () => 7n }],
  ['step', 'step', [5n, true, 42n], no, { hint: () => 7 }, 'witness Uint<0..10> as number'],
  ['step', 'step', [5n, true, 42n], no, { hint: () => 10n }, 'witness Uint<0..10> out of range'],
  ['step', 'step', [5n, true, 42n], no, { hint: () => -1n }],
  ['step', 'step', [5n, true, 42n], no, { hint: () => undefined }],
  ['counter', 'arith', [4n, 4n, 100n], no, { delta: () => '3' }],
  ['counter', 'arith', [4n, 4n, 100n], no, { delta: () => 21n }, 'witness Uint<0..21> = 21'],
  ['counter', 'arith', [4n, 4n, 100n], ok, { delta: () => 20n }, 'witness Uint<0..21> = 20'],
  ['bytes', 'claim', [admin, bytes(8, 3), true], ok, { secret: () => Buffer.alloc(32, 7) }],
  ['bytes', 'claim', [admin, bytes(8, 3), true], no, { secret: () => bytes(31) }, 'witness Bytes<32> short'],
  ['bytes', 'claim', [admin, bytes(8, 3), true], no, { secret: () => Array.from(bytes(32)) }, 'witness Bytes<32> as array'],
  ['bytes', 'claim', [admin, bytes(8, 3), true], no, { secret: () => '07'.repeat(32) }],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3n], true, true], ok, { pick: () => ({ x: 1000n, y: 9n, z: 1 }) }],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3n], true, true], no, { pick: () => ({ x: 1000n, y: 9 }) }, 'witness struct field as number'],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3n], true, true], no, { pick: () => ({ x: 1000n }) }],
  ['shapes', 'move', [{ x: 5n, y: 2n }, [1n, 2n, 3n], true, true], no, { pick: () => null }],
  ['notes', 'save', [1n, 2n, true], ok, { note: () => [] }],
  ['notes', 'save', [1n, 2n, true], no, { note: () => undefined }, 'witness [] given undefined'],
  ['notes', 'save', [1n, 2n, true], no, { note: () => ({}) }, 'witness [] given an object'],
  ['notes', 'save', [1n, 2n, true], no, { note: () => [0n] }, 'witness [] given [0n]'],
  ['extras', 'advance', [0, bytes(32, 1), { is_some: true, value: 500n }, 42n], no, { nonce: () => bytes(33) }],
  ['secp256k1', 'fromWitness', [], ok, { secretPoint: () => KI }],
  ['secp256k1', 'fromWitness', [], no, { secretPoint: () => ({ x: K.x, y: K.y }) }, 'witness point missing identity'],
  ['secp256k1', 'fromWitness', [], no, { secretPoint: () => 5 }],
  ['secp256k1', 'fromWitness', [], no, { secretPoint: () => ({ ...K, x: K.x + KP }) }],
  ['zkir_full', 'everyWitness', [], ok],
  ['zkir_full', 'everyWitness', [], no, { wMixed: () => ({ ...mixed, a: 5 }) }, 'witness struct Field as number'],
  ['zkir_full', 'everyWitness', [], no, { wMixed: () => ({ ...mixed, b: 'yes' }) }],
  ['zkir_full', 'everyWitness', [], no, { wMixed: () => ({ ...mixed, k: KN }) }],
  ['zkir_full', 'everyWitness', [], no, { wMixed: () => ({ a: 5n, b: true, k: 1n }) }],
  ['zkir_full', 'witnessArgs', [K, mixed], no, { wAbout: () => P }, 'witness Field = modulus'],
  ['zkir_full', 'witnessArgs', [K, mixed], no, { wAbout: () => 42 }, 'witness Field as number'],
  ['zkir_full', 'condWitness', [true, K], no, { wPoint: () => ({ ...K, identity: 'no' }) }],
];

// ---------------------------------------------------------------- running
let W = {};
const allWitnesses = { ...nativeWitnesses, ...cryptoWitnesses };
const witnesses = Object.fromEntries(Object.entries(allWitnesses).map(([k, f]) =>
  [k, (ctx, ...a) => (W[k] ? [ctx.privateState, W[k](...a)] : f(ctx, ...a))]));

const loaded = new Map();
async function load(name) {
  if (!loaded.has(name)) {
    const spec = JSON.parse(fs.readFileSync(path.join(OUT, 'lean', name, 'contract.json'), 'utf-8'));
    const mod = await import(path.join(OUT, 'compact', name, 'contract', 'index.js'));
    loaded.set(name, { damp: makeContract(spec, witnesses), compactc: new mod.Contract(witnesses) });
  }
  return loaded.get(name);
}
const cctx = () => rt.createConstructorContext({}, COIN_PK);
const attempt = async (f) => {
  try { return { value: await f() }; } catch (e) { return { error: e instanceof Error ? `${e.name}: ${e.message}` : String(e) }; }
};
async function runOne(c, name, circuit, args) {
  if (circuit === 'constructor') {
    const a = await attempt(() => c.initialState(cctx(), ...args));
    return a.error ? a : { value: show(a.value.currentContractState.data.state.encode()) };
  }
  const init = await c.initialState(cctx(), ...(constructorArgs[name] ?? []));
  const ctx = rt.createCircuitContext({
    circuitId: circuit, contractAddress: rt.dummyContractAddress(), coinPublicKeyOrZswapState: init.currentZswapLocalState.coinPublicKey,
    contractState: startState(name, init.currentContractState.data), privateState: init.currentPrivateState, time: 0,
  });
  const a = await attempt(() => c.circuits[circuit](ctx, ...args));
  return a.error ? a : { value: show(flat(a.value.result)) };
}

let passed = 0, failed = 0, typeErrors = 0;
const counts = { ok: 0, refused: 0 };
for (const [name, circuit, args, expected, w = {}, label] of CASES) {
  const I = await load(name);
  W = w;
  const d = await runOne(I.damp, name, circuit, args);
  const c = await runOne(I.compactc, name, circuit, args);
  const out = (r) => (r.error ? 'refused' : 'ok');
  const what = `${name}.${circuit}(${show(args).slice(0, 80)})${Object.keys(w).length ? ` witness ${Object.keys(w)}` : ''}${label ? ` — ${label}` : ''}`;
  const problems = [];
  if (out(d) !== out(c)) problems.push(`executor ${out(d)}, compactc ${out(c)}`);
  if (out(c) !== expected) problems.push(`expected ${expected}, compactc ${out(c)}`);
  if (out(d) !== expected) problems.push(`expected ${expected}, executor ${out(d)}`);
  if (!d.error && !c.error && d.value !== c.value) problems.push(`results differ: ${d.value.slice(0, 100)} vs ${c.value.slice(0, 100)}`);
  // An argument or witness value compactc refuses at its type check: the executor refuses it
  // before the circuit runs too (at 'arguments', or as the witness's refusal), not later.
  if (c.error?.includes('type error') && d.error && !/arguments:|witness .* refused/.test(d.error)) problems.push('executor refused, but not at the boundary');
  if (c.error?.includes('type error')) typeErrors++;
  if (problems.length === 0) { passed++; counts[expected]++; } else failed++;
  if (problems.length || process.env.VERBOSE) {
    console.log(`${problems.length ? 'FAIL' : 'ok  '} ${what}`);
    for (const p of problems) console.log(`       ${p}`);
    if (problems.length || process.env.VERBOSE) console.log(`       executor: ${(d.error ?? d.value).slice(0, 220)}\n       compactc: ${(c.error ?? c.value).slice(0, 220)}`);
  }
}
console.log(`arg-types: ${passed} passed, ${failed} failed (${CASES.length} cases: ${counts.ok} accepted by both, ${counts.refused} refused by both; ${typeErrors} are compactc type errors)`);
process.exit(failed === 0 ? 0 : 1);
