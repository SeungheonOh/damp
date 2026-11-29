// The calls on the typed example contracts (crypto_hashes, jubjub, secp256k1, secp256r1, ed25519,
// zkir_full) and their witnesses, shared by test/crypto-contracts.mjs (against compactc's generated
// modules) and test/conformance.mjs (against the Lean definition, test/executor.sh).
// A call is [circuit, args] or [circuit, args, 'damp' | 'damp fails'] for a circuit with no Compact
// counterpart (run through the executor alone; 'damp fails': the call must fail).

import * as rt from '@midnight-ntwrk/compact-runtime';
import { typed as T } from '../src/executor.mjs';

const M = T.FF_MODULUS;
const P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
const J = rt.ecMulGenerator(5n), J2 = rt.ecMulGenerator(11n);
const K = rt.secp256k1MulGenerator(3n), K2 = rt.secp256k1MulGenerator(10n);
const R = rt.secp256r1MulGenerator(3n), R2 = rt.secp256r1MulGenerator(10n);
const C = rt.curve25519MulGenerator(3n), C2 = rt.curve25519MulGenerator(10n);
const bytes = (n, seed = 1) => Uint8Array.from({ length: n }, (_, i) => (i * 37 + seed * 11 + 1) & 0xff);
const small = (n, v) => { const b = new Uint8Array(n); b[0] = v; return b; };
const msg = { a: 1n, b: true, n: 99n, d: bytes(40), k: 5n, p: J };
const mixed = { a: 5n, b: true, p: J, k: 77n }, mixed2 = { a: 6n, b: false, p: J2, k: 78n };
const tagged = { tag: 9n, p: J2 };

export const cryptoWitnesses = {
  secretPoint: (ctx) => [ctx.privateState, K2],
  wMixed: (ctx) => [ctx.privateState, mixed],
  wPoint: (ctx) => [ctx.privateState, K],
  wAbout: (ctx, p, x) => [ctx.privateState, 42n],
  wBytes: (ctx) => [ctx.privateState, bytes(16)],
  wBit: (ctx) => [ctx.privateState, true],
};

export const cryptoCalls = {
  crypto_hashes: [
    ['keccakBytes32', [bytes(32)]], ['keccakBytes5', [bytes(5)]], ['keccakBytes100', [bytes(100)]], ['keccakField', [123n]],
    ['keccakVecU8', [[1n, 2n, 3n, 4n]]], ['keccakStruct', [msg]], ['keccakTwice', [bytes(32)]], ['sha512Bytes32', [bytes(32)]],
    ['sha512Bytes5', [bytes(5)]], ['sha512Struct', [msg]], ['sha512ToScalar', [bytes(32)]], ['persistentBytes32', [bytes(32)]],
    ['persistentStruct', [msg]], ['transientBytes32', [bytes(32)]], ['commitPersistent', [bytes(32), bytes(32, 2)]],
    ['commitTransient', [bytes(32), 7n]], ['degrade', [small(32, 9)]], ['upgrade', [1234567n]],
  ],
  jubjub: [
    ['jAdd', [J, J2]], ['jMul', [J, 123456789n]], ['jMulGen', [77n]], ['jNeg', [J]], ['jX', [J]], ['jY', [J2]],
    ['jConstruct', [J.x, J.y]], ['jHashToCurve', [bytes(32)]], ['jMulField', [J, P - 1n]], ['jCombo', [J, J2, 5n, 9n]],
    ['scalarToField', [12345n]], ['pointEq', [J, J]], ['pointEq', [J, J2]], ['pointSelect', [true, J, J2]], ['pointSelect', [false, J, J2]],
    ['setKey', [J]], ['verifyArg', [[1n, 2n, 3n], { announcement: J2, response: 12345n }, J]],
    ['verifyLedger', [[1n, 2n], { announcement: J2, response: 12345n }]],
  ],
  secp256k1: [
    ['kAdd', [K, K2]], ['kMul', [K, 99n]], ['kMulGen', [5n]], ['kX', [K]], ['kY', [K2]], ['scalarAdd', [3n, 4n]],
    ['scalarSub', [3n, 4n]], ['scalarMul', [3n, M['Scalar<Secp256k1>'] - 1n]], ['baseNeg', [7n]], ['baseInv', [7n]], ['baseInv', [0n]], ['scalarLit', []],
    ['bytesToScalar', [bytes(32)]], ['scalarToBytes', [12345n]], ['bytesToBase', [bytes(32)]], ['scalarToField', [5n]],
    ['scalarToField', [M['Scalar<Secp256k1>'] - 1n]], ['fieldToScalar', [77n]], ['pointEq', [K, K]], ['pointEq', [K, K2]],
    ['pointSelect', [true, K, K2]], ['pointDefault', []], ['fromWitness', []], ['readPoint', []], ['condWrite', [true, K]],
    ['condWrite', [false, K2]], ['readPoint', []], ['keyInsert', [5n, K]], ['keyLookup', [5n]], ['keyKnown', [5n]], ['keyKnown', [6n]],
    ['seenInsert', [K]], ['logPush', [9n]], ['treeInsert', [K]], ['setKey', [K]], ['ethAddress', [K2]],
    ['verifyArg', [bytes(32), { r: 5n, s: 7n }, K]], ['verifyLedger', [bytes(32), { r: 5n, s: 7n }]],
  ],
  secp256r1: [
    ['rAdd', [R, R2]], ['rMul', [R, 12345n]], ['rMulGen', [3n]], ['rX', [R]], ['rY', [R]], ['baseAll', [3n, 4n]],
    ['bytesToScalar', [bytes(32)]], ['scalarDefault', []], ['setKey', [R]], ['verifyArg', [bytes(32), { r: 5n, s: 7n }, R]],
    ['verifyLedger', [bytes(32), { r: 5n, s: 7n }]],
  ],
  ed25519: [
    ['cAdd', [C, C2]], ['cMul', [C, 2n]], ['cMulGen', [10n]], ['cX', [C]], ['cY', [C]], ['scalarAll', [3n, 4n]],
    ['bytesToBase', [bytes(32)]], ['bytes64ToScalar', [bytes(64)]], ['scalarToBytes', [12345n]], ['pointDefault', []], ['setKey', [C]],
    ['verifyArg', [bytes(5), { r: C2, s: 9n }, C]], ['verifyLedger', [bytes(32), { r: C2, s: 9n }]],
  ],
  zkir_full: [
    ['everyType', [J, 5n, K, 6n, 7n, R, 8n, 9n, C, 10n, 11n, bytes(64)]], ['everyWitness', []], ['witnessArgs', [K, mixed]],
    ['eqMixed', [mixed, mixed]], ['eqMixed', [mixed, mixed2]], ['selMixed', [true, mixed, mixed2]], ['selMixed', [false, mixed, mixed2]],
    ['defMixed', []], ['setTagged', [tagged]], ['getTagged', []], ['condWitness', [true, K2]], ['condWitness', [false, K2]],
    ['condWrite', [true, K]], ['condRead', [true, K2]], ['condRead', [false, K2]], ['mapInsert', [5n, C]], ['mapLookup', [5n]],
    ['setInsert', [J]], ['setMember', [J]], ['setMember', [J2]], ['sliceMid', [bytes(8)]], ['sliceAcross', [bytes(64)]],
    ['sliceTail', [bytes(32)]], ['index3', [bytes(8)]], ['index35', [bytes(40)]], ['concat', [bytes(4), bytes(4, 2)]],
    ['concat40', [bytes(20), bytes(20, 2)]], ['build', [bytes(4), 200n]], ['toVec', [bytes(4)]], ['fromVec', [[1n, 2n, 3n, 255n]]],
    ['reverse4', [bytes(4)]], ['eqBytes', [bytes(33), bytes(33)]], ['eqBytes', [bytes(33), bytes(33, 2)]], ['bytesToField', [small(32, 5)]],
    ['bytes64ToField', [small(64, 6)]], ['fieldToBytes', [P - 1n]], ['fieldToJubjubScalar', [12345n]], ['jubjubScalarToField', [54321n]],
    // no Compact counterpart
    ['packBytes', [bytes(40)], 'damp'], ['unpackBytes', [bytes(40)], 'damp'], ['sliceReverse', [bytes(8)], 'damp'],
    ['nthConcat', [bytes(4), bytes(4, 2)], 'damp'], ['byteOf', [bytes(4)], 'damp'], ['bits', [true, false, true], 'damp'],
    ['bits', [true, true, true], 'damp'], ['lowHigh', [bytes(32)], 'damp'], ['scalarBytes', [12345n, 678n, bytes(16)], 'damp'],
    ['same', [K, K, bytes(4), bytes(4), true], 'damp'], ['same', [K, K2, bytes(4), bytes(4), false], 'damp'],
    ['same', [K, K2, bytes(4), bytes(4), true], 'damp fails'], ['same', [K, K, bytes(4), bytes(4, 2), false], 'damp fails'],
    ['defaults', [], 'damp'], ['selectTyped', [true, true, false, 7n, 9n, bytes(4), bytes(4)], 'damp'],
    ['storeTyped', [bytes(32), true, 200n], 'damp'], ['loadTyped', [], 'damp'], ['typedWitnesses', [], 'damp'],
    ['fieldInverse', [7n], 'damp'], ['fieldInverse', [0n], 'damp fails'], ['hashEncoded', [mixed], 'damp'],
    ['setMixed', [mixed], 'damp'], ['getMixed', [], 'damp'],
  ],
};
