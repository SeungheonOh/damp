// The typed example contracts (crypto_hashes, jubjub, secp256k1, secp256r1, ed25519, zkir_full) at
// all seven optimization levels (--no-opt, default, --O2, --O3, --ledger-opt, --O2 --ledger-opt,
// --O3 --ledger-opt), each call sequence run from a fresh state at every level. Against --no-opt,
// each call must give the same result or refusal and identical proof data (input, output, public
// and private transcripts), each sequence must leave the same ledger state, and Midnight's checker
// (zkir-v3) must accept each level's proof data against that level's ZKIR. The sequences: the call
// table of crypto-calls.mjs (one sequence per contract) and the adversarial cases of the typed
// audit (identity, low-order and off-curve points, scalars at and over their moduli, inv(0),
// casts at the modulus boundaries, slices at the ends, multi-block hashes, typed values in every
// ledger structure, invalid typed witness results, valid / malleated / degenerate signatures).
//   node test/crypto-levels.mjs <test/opt.sh output dir>   (ONLY=<contract>, VERBOSE=1)
import path from 'node:path';
import fs from 'node:fs';
import crypto from 'node:crypto';
import * as rt from '@midnight-ntwrk/compact-runtime';
import { makeContract } from '../src/executor.mjs';
import { checkProofData } from '../harness/check.mjs';
import { toJson, proofDataOf } from '../harness/json.mjs';
import { cryptoWitnesses, cryptoCalls } from './crypto-calls.mjs';

const ROOT = path.resolve(process.argv[2]);
// test/opt.sh's directories: --no-opt, default, --O2, --O3, then the same with --ledger-opt.
const LEVELS = ['plain', 'opt', 'full', 'max', 'lo', 'fulllo', 'maxlo'];
const COIN_PK = '3c'.repeat(32);
const show = (x) => toJson(x, 0);
const P = rt.MODULUS ?? 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n;
const mod = (a, m) => ((a % m) + m) % m;
const powm = (b, e, m) => { let r = 1n; b = mod(b, m); while (e > 0n) { if (e & 1n) r = r * b % m; b = b * b % m; e >>= 1n; } return r; };
const invm = (a, m) => powm(a, m - 2n, m);
const le = (n, len) => { const b = new Uint8Array(len); for (let i = 0; i < len; i++) { b[i] = Number(n & 0xffn); n >>= 8n; } return b; };
const be = (n, len) => le(n, len).reverse();
const fromLE = (b) => { let n = 0n; for (let i = b.length - 1; i >= 0; i--) n = (n << 8n) | BigInt(b[i]); return n; };
const fromBE = (b) => fromLE(Uint8Array.from(b).reverse());
const fill = (n, v) => new Uint8Array(n).fill(v);
const bytes = (n, seed = 1) => Uint8Array.from({ length: n }, (_, i) => (i * 37 + seed * 11 + 1) & 0xff);

// ---------- curve constants
const JR = rt.JUBJUB_SCALAR_MODULUS;
const KN = rt.SECP256K1_SCALAR_MODULUS, KP = rt.SECP256K1_BASE_MODULUS;
const RN = rt.SECP256R1_SCALAR_MODULUS, RP = rt.SECP256R1_BASE_MODULUS;
const CL = rt.CURVE25519_SCALAR_MODULUS, CP = rt.CURVE25519_BASE_MODULUS;
const J = rt.ecMulGenerator(5n), J2 = rt.ecMulGenerator(11n);
const JI = { x: 0n, y: 1n }, JT2 = { x: 0n, y: P - 1n };       // Jubjub identity, order-2 point
const K = rt.secp256k1MulGenerator(3n), KG = rt.secp256k1MulGenerator(1n);
const KI = { x: 0n, y: 0n, identity: true }, KOFF = { x: 1n, y: 1n, identity: false };
const R = rt.secp256r1MulGenerator(3n);
const RI = { x: 0n, y: 0n, identity: true }, ROFF = { x: 1n, y: 1n, identity: false };
const C = rt.curve25519MulGenerator(3n), C2 = rt.curve25519MulGenerator(10n);
const CI = { x: 0n, y: 1n }, CT2 = { x: 0n, y: CP - 1n };
const SQRTM1 = powm(2n, (CP - 1n) / 4n, CP);
const CT4 = { x: SQRTM1, y: 0n };                                  // order 4
// order-8 point from libsodium's blocklist: y LE = 26e8958f...fc05 (x even/odd recovered)
const ED_D = mod(-121665n * invm(121666n, CP), CP);
const edX = (y, sign) => {                                         // x from y on -x^2+y^2=1+dx^2y^2
  const u = mod(y * y - 1n, CP), v = mod(ED_D * y * y + 1n, CP);
  const x2 = mod(u * invm(v, CP), CP);
  let x = powm(x2, (CP + 3n) / 8n, CP);
  if (mod(x * x - x2, CP) !== 0n) x = mod(x * SQRTM1, CP);
  if (mod(x * x - x2, CP) !== 0n) return null;
  if ((x & 1n) !== BigInt(sign)) x = mod(-x, CP);
  return x;
};
const y8 = fromLE(Buffer.from('26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05', 'hex'));
const CT8 = { x: edX(y8, 0), y: y8 };
const COFF = { x: 1n, y: 1n };

// ---------- signatures
const edEnc = (p) => { const b = le(p.y, 32); b[31] |= Number(p.x & 1n) << 7; return b; };
const sha512 = (...bs) => new Uint8Array(crypto.createHash('sha512').update(Buffer.concat(bs.map((b) => Buffer.from(b)))).digest());
const edSign = (a, r, msg, A = rt.curve25519MulGenerator(a)) => {
  const Rp = rt.curve25519MulGenerator(r);
  const k = mod(fromLE(sha512(edEnc(Rp), edEnc(A), msg)), CL);
  return { A, sig: { r: Rp, s: mod(r + k * a, CL) }, k };
};
const nodeEdVerify = (A, sig, msg) => {
  const pub = crypto.createPublicKey({ key: Buffer.concat([Buffer.from('302a300506032b6570032100', 'hex'), edEnc(A)]), format: 'der', type: 'spki' });
  return crypto.verify(null, Buffer.from(msg), pub, Buffer.concat([edEnc(sig.r), le(sig.s, 32)]));
};
const ecdsaNode = (curve, msg) => {
  const { privateKey, publicKey } = crypto.generateKeyPairSync('ec', { namedCurve: curve });
  const jwk = publicKey.export({ format: 'jwk' });
  const sig = crypto.sign('sha256', Buffer.from(msg), { key: privateKey, dsaEncoding: 'ieee-p1363' });
  const h = new Uint8Array(crypto.createHash('sha256').update(Buffer.from(msg)).digest());
  return {
    key: { x: fromBE(Buffer.from(jwk.x, 'base64url')), y: fromBE(Buffer.from(jwk.y, 'base64url')), identity: false },
    sig: { r: fromBE(sig.subarray(0, 32)), s: fromBE(sig.subarray(32)) }, h,
  };
};
const k1 = ecdsaNode('secp256k1', 'hello k1'), r1 = ecdsaNode('prime256v1', 'hello r1');
const vec3 = new rt.CompactTypeVector(3, rt.CompactTypeField), vec2 = new rt.CompactTypeVector(2, rt.CompactTypeField);
const jsk = 123456789n, JPK = rt.jubjubSchnorrVerifyingKey(jsk);
const schnorr3 = rt.jubjubSchnorrSign(vec3, [1n, 2n, 3n], jsk);
const schnorr2 = rt.jubjubSchnorrSign(vec2, [1n, 2n], jsk);
const ed = edSign(777n, 999n, bytes(5));
const ed32 = edSign(777n, 1001n, bytes(32));
// small-order key T4: s = r and k ≡ 0 mod 4 makes [s]B = R + [k]T4 (cofactorless accepts)
let edSmall = null;
for (let r = 1n; r < 200n && !edSmall; r++) {
  const m = le(r, 5), Rp = rt.curve25519MulGenerator(r);
  const k = mod(fromLE(sha512(edEnc(Rp), edEnc(CT4), m)), CL);
  if (k % 4n === 0n) edSmall = { m, sig: { r: Rp, s: r } };
}
// mixed-order key A + T8 with cofactorless-valid sig computed in Compact's own terms
const edMixedA = rt.curve25519Add(rt.curve25519MulGenerator(777n), CT8);
let edMixed = null;
for (let r = 1n; r < 400n && !edMixed; r++) {
  const m = le(r, 5), Rp = rt.curve25519MulGenerator(r);
  const k = mod(fromLE(sha512(edEnc(Rp), edEnc(edMixedA), m)), CL);
  if (k % 8n === 0n) edMixed = { m, sig: { r: Rp, s: mod(r + k * 777n, CL) } };
}
// cofactored-only: R' = R + T8 with k ≡ 0 mod 8 fails cofactorless check, passes cofactored
let edCof = null;
for (let r = 1n; r < 400n && !edCof; r++) {
  const m = le(r + 1000n, 5), Rp = rt.curve25519Add(rt.curve25519MulGenerator(r), CT8);
  const A = rt.curve25519MulGenerator(777n);
  const k = mod(fromLE(sha512(edEnc(Rp), edEnc(A), m)), CL);
  edCof = { m, sig: { r: Rp, s: mod(r + k * 777n, CL) } };
}

// ---------- witnesses (overridable per case)
let W = {};
const base = {
  secretPoint: () => rt.secp256k1MulGenerator(10n), wMixed: () => ({ a: 5n, b: true, p: J, k: 77n }),
  wPoint: () => K, wAbout: () => 42n, wBytes: () => bytes(16), wBit: () => true,
};
const witnesses = Object.fromEntries(Object.keys(base).map((k) => [k, (ctx, ...a) => [ctx.privateState, (W[k] ?? base[k])(...a)]]));

const msg = { a: 1n, b: true, n: 99n, d: bytes(40), k: 5n, p: J };
// The adversarial sequences. Case: [label, [[circuit, args], ...], {witness overrides}]
const CASES = {
  crypto_hashes: [
    ['keccak empty-ish 5', [['keccakBytes5', [fill(5, 0)]]]],
    ['keccak 100 ff', [['keccakBytes100', [fill(100, 0xff)]]]],
    ['keccakField P-1', [['keccakField', [P - 1n]]]],
    ['keccakField 0', [['keccakField', [0n]]]],
    ['keccakStruct k=n-1 (multi-block)', [['keccakStruct', [{ ...msg, k: KN - 1n }]]]],
    ['keccakStruct k=0 p=I', [['keccakStruct', [{ ...msg, k: 0n, p: JI }]]]],
    ['sha512Struct k=n-1 (2 blocks)', [['sha512Struct', [{ ...msg, k: KN - 1n }]]]],
    ['sha512Struct k=0', [['sha512Struct', [{ ...msg, k: 0n, n: 2n ** 64n - 1n }]]]],
    ['sha512Bytes5 zeros', [['sha512Bytes5', [fill(5, 0)]]]],
    ['sha512ToScalar ff', [['sha512ToScalar', [fill(32, 0xff)]]]],
    ['persistentStruct k=n-1', [['persistentStruct', [{ ...msg, k: KN - 1n }]]]],
    ['keccakStruct k=n (out of range)', [['keccakStruct', [{ ...msg, k: KN }]]]],
    ['keccakStruct n=2^64 (out of range)', [['keccakStruct', [{ ...msg, n: 2n ** 64n }]]]],
    ['keccakStruct p off-curve', [['keccakStruct', [{ ...msg, p: { x: 1n, y: 1n } }]]]],
    ['degrade ff', [['degrade', [fill(32, 0xff)]]]],
    ['upgrade P-1', [['upgrade', [P - 1n]]]],
    ['upgrade 0', [['upgrade', [0n]]]],
    ['keccakField P (out of range)', [['keccakField', [P]]]],
  ],
  jubjub: [
    ['add I+I', [['jAdd', [JI, JI]]]], ['add J+T2', [['jAdd', [J, JT2]]]], ['neg I', [['jNeg', [JI]]]],
    ['neg T2', [['jNeg', [JT2]]]], ['mul J*0', [['jMul', [J, 0n]]]], ['mul J*(r-1)', [['jMul', [J, JR - 1n]]]],
    ['mul T2*3', [['jMul', [JT2, 3n]]]], ['mul J*r (oor)', [['jMul', [J, JR]]]], ['mul J*-1 (oor)', [['jMul', [J, -1n]]]],
    ['mulGen 0', [['jMulGen', [0n]]]], ['construct 1,1 (off)', [['jConstruct', [1n, 1n]]]],
    ['construct 0,1', [['jConstruct', [0n, 1n]]]], ['construct 0,P-1', [['jConstruct', [0n, P - 1n]]]],
    ['construct x=P (oor)', [['jConstruct', [P, 1n]]]], ['add offcurve arg', [['jAdd', [{ x: 1n, y: 1n }, J]]]],
    ['add x>=P arg', [['jAdd', [{ x: P, y: 1n }, J]]]], ['mulField P-1', [['jMulField', [J, P - 1n]]]],
    ['mulField 0', [['jMulField', [J, 0n]]]], ['mulField r', [['jMulField', [J, JR]]]],
    ['scalarToField r-1', [['scalarToField', [JR - 1n]]]], ['eq I I', [['pointEq', [JI, JI]]]], ['eq I T2', [['pointEq', [JI, JT2]]]],
    ['h2c zeros', [['jHashToCurve', [fill(32, 0)]]]], ['h2c ff', [['jHashToCurve', [fill(32, 0xff)]]]],
    ['schnorr valid', [['verifyArg', [[1n, 2n, 3n], schnorr3, JPK]]]],
    ['schnorr wrong msg', [['verifyArg', [[1n, 2n, 4n], schnorr3, JPK]]]],
    ['schnorr key=I', [['verifyArg', [[1n, 2n, 3n], schnorr3, JI]]]],
    ['schnorr key=T2', [['verifyArg', [[1n, 2n, 3n], { announcement: JI, response: 0n }, JT2]]]],
    ['schnorr ann=I resp=0', [['verifyArg', [[1n, 2n, 3n], { announcement: JI, response: 0n }, JPK]]]],
    ['schnorr resp>=r (field resp)', [['verifyArg', [[1n, 2n, 3n], { ...schnorr3, response: schnorr3.response + JR }, JPK]]]],
    ['schnorr ann offcurve', [['verifyArg', [[1n, 2n, 3n], { announcement: { x: 1n, y: 1n }, response: 1n }, JPK]]]],
    ['ledger schnorr valid', [['setKey', [JPK]], ['verifyLedger', [[1n, 2n], schnorr2]]]],
    ['ledger schnorr bad', [['setKey', [JPK]], ['verifyLedger', [[1n, 3n], schnorr2]]]],
    ['ledger schnorr default key', [['verifyLedger', [[1n, 2n], schnorr2]]]],
  ],
  secp256k1: [
    ['add K+(-K)', [['kAdd', [K, rt.secp256k1MulGenerator(KN - 3n)]]]], ['add I+I', [['kAdd', [KI, KI]]]],
    ['add I+K', [['kAdd', [KI, K]]]], ['mul K*0', [['kMul', [K, 0n]]]], ['mul I*5', [['kMul', [KI, 5n]]]],
    ['mul K*n (oor)', [['kMul', [K, KN]]]], ['mulGen 0', [['kMulGen', [0n]]]], ['x(I)', [['kX', [KI]]]], ['y(I)', [['kY', [KI]]]],
    ['add offcurve', [['kAdd', [KOFF, K]]]], ['add x>=p', [['kAdd', [{ ...K, x: K.x + KP }, K]]]],
    ['add I with x!=0', [['kAdd', [{ x: 5n, y: 7n, identity: true }, K]]]], ['missing identity', [['kAdd', [{ x: K.x, y: K.y }, K]]]],
    ['baseInv 0', [['baseInv', [0n]]]], ['baseNeg 0', [['baseNeg', [0n]]]], ['baseNeg p (oor)', [['baseNeg', [KP]]]],
    ['scalarSub 0-1', [['scalarSub', [0n, 1n]]]], ['bytesToScalar ff', [['bytesToScalar', [fill(32, 0xff)]]]],
    ['bytesToScalar n', [['bytesToScalar', [le(KN, 32)]]]], ['bytesToScalar n-1', [['bytesToScalar', [le(KN - 1n, 32)]]]],
    ['bytesToBase p', [['bytesToBase', [le(KP, 32)]]]], ['bytesToBase p-1', [['bytesToBase', [le(KP - 1n, 32)]]]],
    ['scalarToField n-1', [['scalarToField', [KN - 1n]]]], ['scalarToField P', [['scalarToField', [P]]]],
    ['scalarToField P-1', [['scalarToField', [P - 1n]]]], ['fieldToScalar P-1', [['fieldToScalar', [P - 1n]]]],
    ['scalarToBytes n-1', [['scalarToBytes', [KN - 1n]]]], ['eq I I', [['pointEq', [KI, KI]]]], ['default', [['pointDefault', []]]],
    ['witness identity', [['fromWitness', []]], { secretPoint: () => KI }],
    ['witness offcurve', [['fromWitness', []]], { secretPoint: () => KOFF }],
    ['witness x>=p', [['fromWitness', []]], { secretPoint: () => ({ ...K, x: K.x + KP }) }],
    ['witness missing identity', [['fromWitness', []]], { secretPoint: () => ({ x: K.x, y: K.y }) }],
    ['witness number', [['fromWitness', []]], { secretPoint: () => 5 }],
    ['ledger cells I', [['condWrite', [true, KI]], ['readPoint', []], ['keyInsert', [KN - 1n, KI]], ['keyLookup', [KN - 1n]],
      ['keyKnown', [KN - 1n]], ['seenInsert', [KI]], ['logPush', [KP - 1n]], ['treeInsert', [KI]], ['setKey', [KI]]]],
    ['keyLookup missing', [['keyLookup', [7n]]]],
    ['eth G', [['ethAddress', [KG]]]], ['eth I', [['ethAddress', [KI]]]], ['eth off', [['ethAddress', [KOFF]]]],
    ['ecdsa valid (node)', [['verifyArg', [k1.h, k1.sig, k1.key]]]],
    ['ecdsa high-s', [['verifyArg', [k1.h, { r: k1.sig.r, s: KN - k1.sig.s }, k1.key]]]],
    ['ecdsa wrong hash', [['verifyArg', [fill(32, 1), k1.sig, k1.key]]]],
    ['ecdsa r=0 s=1 h=0 (forgery?)', [['verifyArg', [fill(32, 0), { r: 0n, s: 1n }, k1.key]]]],
    ['ecdsa r=0 s=1 h=0 key=G', [['verifyArg', [fill(32, 0), { r: 0n, s: 1n }, KG]]]],
    ['ecdsa s=0', [['verifyArg', [k1.h, { r: k1.sig.r, s: 0n }, k1.key]]]],
    ['ecdsa r=0', [['verifyArg', [k1.h, { r: 0n, s: k1.sig.s }, k1.key]]]],
    ['ecdsa r=n (oor)', [['verifyArg', [k1.h, { r: KN, s: 1n }, k1.key]]]],
    ['ecdsa key=I', [['verifyArg', [k1.h, k1.sig, KI]]]], ['ecdsa key off', [['verifyArg', [k1.h, k1.sig, KOFF]]]],
    ['ecdsa h=ff', [['verifyArg', [fill(32, 0xff), { r: 5n, s: 7n }, k1.key]]]],
    ['ledger ecdsa valid', [['setKey', [k1.key]], ['verifyLedger', [k1.h, k1.sig]]]],
    ['ledger ecdsa default key', [['verifyLedger', [k1.h, k1.sig]]]],
    ['ledger ecdsa forgery', [['setKey', [k1.key]], ['verifyLedger', [fill(32, 0), { r: 0n, s: 1n }]]]],
  ],
  secp256r1: [
    ['add R+(-R)', [['rAdd', [R, rt.secp256r1MulGenerator(RN - 3n)]]]], ['add I+I', [['rAdd', [RI, RI]]]],
    ['mul R*0', [['rMul', [R, 0n]]]], ['mul R*n', [['rMul', [R, RN]]]], ['x(I)', [['rX', [RI]]]],
    ['add off', [['rAdd', [ROFF, R]]]], ['baseAll 0,0 (inv 0)', [['baseAll', [0n, 0n]]]], ['baseAll p-1', [['baseAll', [RP - 1n, 1n]]]],
    ['bytesToScalar ff', [['bytesToScalar', [fill(32, 0xff)]]]], ['bytesToScalar n', [['bytesToScalar', [le(RN, 32)]]]],
    ['ecdsa valid (node)', [['verifyArg', [r1.h, r1.sig, r1.key]]]],
    ['ecdsa high-s', [['verifyArg', [r1.h, { r: r1.sig.r, s: RN - r1.sig.s }, r1.key]]]],
    ['ecdsa r=0 s=1 h=0', [['verifyArg', [fill(32, 0), { r: 0n, s: 1n }, r1.key]]]],
    ['ecdsa s=0', [['verifyArg', [r1.h, { r: r1.sig.r, s: 0n }, r1.key]]]],
    ['ecdsa key=I', [['verifyArg', [r1.h, r1.sig, RI]]]], ['ecdsa key off', [['verifyArg', [r1.h, r1.sig, ROFF]]]],
    ['ledger ecdsa valid', [['setKey', [r1.key]], ['verifyLedger', [r1.h, r1.sig]]]],
    ['ledger ecdsa forgery', [['setKey', [r1.key]], ['verifyLedger', [fill(32, 0), { r: 0n, s: 1n }]]]],
  ],
  ed25519: [
    ['add I+I', [['cAdd', [CI, CI]]]], ['add T2+T4', [['cAdd', [CT2, CT4]]]], ['add C+T8', [['cAdd', [C, CT8]]]],
    ['mul T8*8', [['cMul', [CT8, 8n]]]], ['mul C*0', [['cMul', [C, 0n]]]], ['mul C*L (oor)', [['cMul', [C, CL]]]],
    ['x(T4)', [['cX', [CT4]]]], ['add off', [['cAdd', [COFF, C]]]], ['add x>=p', [['cAdd', [{ x: C.x + CP, y: C.y }, C]]]],
    ['scalarAll 0,0 (inv 0)', [['scalarAll', [0n, 0n]]]], ['bytesToBase ff', [['bytesToBase', [fill(32, 0xff)]]]],
    ['bytesToBase p', [['bytesToBase', [le(CP, 32)]]]], ['bytes64ToScalar ff', [['bytes64ToScalar', [fill(64, 0xff)]]]],
    ['scalarToBytes L-1', [['scalarToBytes', [CL - 1n]]]], ['default', [['pointDefault', []]]],
    ['ed valid (node-checked)', [['verifyArg', [bytes(5), ed.sig, ed.A]]]],
    ['ed wrong msg', [['verifyArg', [bytes(5, 2), ed.sig, ed.A]]]],
    ['ed S=L (oor)', [['verifyArg', [bytes(5), { ...ed.sig, s: CL }, ed.A]]]],
    ['ed S+L (oor)', [['verifyArg', [bytes(5), { ...ed.sig, s: ed.sig.s + CL }, ed.A]]]],
    ['ed key=I', [['verifyArg', [bytes(5), ed.sig, CI]]]], ['ed key=T2', [['verifyArg', [bytes(5), ed.sig, CT2]]]],
    ['ed small-order key T4', [['verifyArg', [edSmall.m, edSmall.sig, CT4]]]],
    ['ed mixed-order key', [['verifyArg', [edMixed.m, edMixed.sig, edMixedA]]]],
    ['ed R+T8 (cofactored-only valid)', [['verifyArg', [edCof.m, edCof.sig, rt.curve25519MulGenerator(777n)]]]],
    ['ed R=I s=0 key T8', [['verifyArg', [fill(5, 0), { r: CI, s: 0n }, CT8]]]],
    ['ed all-zero-ish (R=I,s=0,key T4)', [['verifyArg', [fill(5, 0), { r: CI, s: 0n }, CT4]]]],
    ['ed R off-curve', [['verifyArg', [bytes(5), { r: COFF, s: 1n }, ed.A]]]],
    ['ledger ed valid', [['setKey', [ed32.A]], ['verifyLedger', [bytes(32), ed32.sig]]]],
    ['ledger ed default key', [['verifyLedger', [bytes(32), ed32.sig]]]],
  ],
  zkir_full: [
    ['bytesToField ff', [['bytesToField', [fill(32, 0xff)]]]], ['bytesToField P', [['bytesToField', [le(P, 32)]]]],
    ['bytesToField P-1', [['bytesToField', [le(P - 1n, 32)]]]], ['bytes64ToField ff', [['bytes64ToField', [fill(64, 0xff)]]]],
    ['bytes64ToField P', [['bytes64ToField', [le(P, 64)]]]], ['fieldToBytes 0', [['fieldToBytes', [0n]]]],
    ['fieldToJubjubScalar P-1', [['fieldToJubjubScalar', [P - 1n]]]], ['fieldToJubjubScalar r', [['fieldToJubjubScalar', [JR]]]],
    ['jubjubScalarToField r-1', [['jubjubScalarToField', [JR - 1n]]]], ['jubjubScalarToField r', [['jubjubScalarToField', [JR]]]],
    ['index35 ff', [['index35', [fill(40, 0xff)]]]], ['sliceTail ff', [['sliceTail', [fill(32, 0xff)]]]],
    ['sliceAcross', [['sliceAcross', [Uint8Array.from({ length: 64 }, (_, i) => 255 - i)]]]],
    ['fromVec 256 (oor)', [['fromVec', [[1n, 2n, 3n, 256n]]]]], ['build u=255', [['build', [fill(4, 0xff), 255n]]]],
    ['build u=256 (oor)', [['build', [fill(4, 0xff), 256n]]]],
    ['everyType identities', [['everyType', [JI, 0n, KI, KN - 1n, KP - 1n, RI, RN - 1n, RP - 1n, CI, CL - 1n, CP - 1n, fill(64, 0xff)]]]],
    ['everyType offcurve r1', [['everyType', [J, 0n, K, 1n, 1n, ROFF, 1n, 1n, C, 1n, 1n, fill(64, 0)]]]],
    ['map typed', [['mapInsert', [KN - 1n, CT8]], ['mapLookup', [KN - 1n]]]], ['set I', [['setInsert', [JI]], ['setMember', [JI]], ['setMember', [JT2]]]],
    ['condWitness offcurve', [['condWitness', [true, K]]], { wPoint: () => KOFF }],
    ['condWitness offcurve unused', [['condWitness', [false, K]]], { wPoint: () => KOFF }],
    ['condWitness identity', [['condWitness', [true, K]]], { wPoint: () => KI }],
    ['everyWitness mixed k=n', [['everyWitness', []]], { wMixed: () => ({ a: 5n, b: true, p: J, k: KN }) }],
    ['everyWitness mixed p off', [['everyWitness', []]], { wMixed: () => ({ a: 5n, b: true, p: { x: 1n, y: 1n }, k: 1n }) }],
    ['witnessArgs ret P', [['witnessArgs', [K, msg && { a: 5n, b: true, p: J, k: 77n }]]], { wAbout: () => P }],
    ['setTagged I', [['setTagged', [{ tag: 0n, p: JI }]], ['getTagged', []]]],
    ['defMixed', [['defMixed', []]]],
    // circuits with no Compact counterpart (Damp-only)
    ['D fieldInverse 0', [['fieldInverse', [0n]]]], ['D defaults', [['defaults', []]]],
    ['D typedWitnesses bad bytes', [['typedWitnesses', []]], { wBytes: () => bytes(15) }],
    ['D typedWitnesses ok', [['typedWitnesses', []]]],
    ['D hashEncoded k=n-1', [['hashEncoded', [{ a: 5n, b: true, p: J, k: KN - 1n }]]]],
  ],
};

// ---------------------------------------------------------------- running
// The call table of crypto-calls.mjs, one sequence per contract (each call from the state the
// previous one left), with its own witnesses.
const tableW = Object.fromEntries(Object.entries(cryptoWitnesses).map(([k, f]) => [k, (...a) => f({ privateState: {} }, ...a)[1]]));
for (const [name, calls] of Object.entries(cryptoCalls)) CASES[name].unshift(['crypto-calls table', calls.map(([c, a]) => [c, a]), tableW]);

const attempt = async (f) => { try { return { value: await f() }; } catch (e) { return { error: String(e?.message ?? e) }; } };
const ctxOf = (cid, init, state) => rt.createCircuitContext({ circuitId: cid, contractAddress: rt.dummyContractAddress(),
  coinPublicKeyOrZswapState: init.currentZswapLocalState.coinPublicKey, contractState: state, privateState: init.currentPrivateState, time: 0 });
const cctx = () => rt.createConstructorContext({}, COIN_PK);

let passed = 0, failed = 0, calls = 0, checks = 0, refusals = 0, sequences = 0;
const report = (ok, label, detail = '') => {
  if (ok) passed++; else failed++;
  if (!ok || process.env.VERBOSE) console.log(`${ok ? 'ok   ' : 'FAIL '} ${label}${detail ? '  ' + detail : ''}`);
};

for (const [name, cases] of Object.entries(CASES)) {
  if (process.env.ONLY && process.env.ONLY !== name) continue;
  const t0 = Date.now();
  const I = Object.fromEntries(LEVELS.map((l) => {
    const dir = path.join(ROOT, l, name);
    return [l, { dir, c: makeContract(JSON.parse(fs.readFileSync(path.join(dir, 'contract.json'), 'utf-8')), witnesses) }];
  }));
  for (const [label, seq, opts = {}] of cases) {
    W = opts;
    sequences++;
    const st = {};
    for (const l of LEVELS) {
      const init = await I[l].c.initialState(cctx());
      st[l] = { init, s: init.currentContractState.data, out: [] };
      for (const [circuit, args] of seq) {
        const a = await attempt(() => I[l].c.circuits[circuit](ctxOf(circuit, st[l].init, st[l].s), ...args));
        const rec = {};
        if (a.error) rec.err = a.error;
        else {
          rec.res = show(a.value.result);
          rec.pd = show(proofDataOf(a.value.context.callProofDataTrace.at(-1)));
          st[l].s = a.value.context.callContext.currentQueryContext.state;
          const ck = await checkProofData({ compiledDir: I[l].dir, circuitId: circuit, proofData: proofDataOf(a.value.context.callProofDataTrace.at(-1)) });
          checks++;
          rec.chk = ck.ok ? null : ck.error;
        }
        st[l].out.push(rec);
      }
    }
    const where = `${name} | ${label}`;
    seq.forEach(([circuit, args], i) => {
      calls++;
      const r0 = st.plain.out[i];
      if (r0.err) refusals++;
      const what = `${where} | ${circuit}(${show(args).slice(0, 60)})`;
      for (const l of LEVELS) {
        const r = st[l].out[i];
        if (l !== 'plain') {
          report(!!r.err === !!r0.err && (r.err || r.res === r0.res), `${what} @${l}: same ${r0.err ? 'refusal' : 'result'} as --no-opt`,
            r.err || r0.err ? `${r.err ?? r.res} vs ${r0.err ?? r0.res}`.slice(0, 300) : `${r.res} vs ${r0.res}`.slice(0, 300));
          if (!r.err && !r0.err) report(r.pd === r0.pd, `${what} @${l}: proof data as --no-opt's`, `\n  ${r.pd.slice(0, 400)}\n  ${r0.pd.slice(0, 400)}`);
        }
        if (!r.err) report(r.chk === null, `${what} @${l}: the checker accepts the proof data against this level's ZKIR`, r.chk ?? '');
      }
    });
    const enc = (s) => show(s.state.encode());
    for (const l of LEVELS) if (l !== 'plain') report(enc(st[l].s) === enc(st.plain.s), `${where} @${l}: ledger state afterwards as --no-opt's`);
  }
  console.log(`${name}: ${cases.length} sequences at ${LEVELS.length} levels, ${((Date.now() - t0) / 1000).toFixed(1)}s`);
}
console.log(`crypto-levels: ${passed} passed, ${failed} failed (${sequences} sequences, ${calls} calls of which ${refusals} refused, at ${LEVELS.length} levels; ${checks} proof data checked)`);
process.exit(failed === 0 ? 0 : 1);
