import type * as __compactRuntime from '@midnight-ntwrk/compact-runtime';

export type Witnesses<PS> = {
}

export type ImpureCircuits<PS> = {
  jAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint,
       b_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jNeg(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  jY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  jConstruct(context: __compactRuntime.CircuitContext<PS>,
             x_0: bigint,
             y_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jHashToCurve(context: __compactRuntime.CircuitContext<PS>, x_0: Uint8Array): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jHashToCurveStruct(context: __compactRuntime.CircuitContext<PS>,
                     x_0: [bigint, __compactRuntime.JubjubPoint, bigint]): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMulField(context: __compactRuntime.CircuitContext<PS>,
            a_0: __compactRuntime.JubjubPoint,
            s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jCombo(context: __compactRuntime.CircuitContext<PS>,
         a_0: __compactRuntime.JubjubPoint,
         b_0: __compactRuntime.JubjubPoint,
         s_0: bigint,
         t_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  kAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256k1Point,
       b_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256k1Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  kY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  rAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256r1Point,
       b_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256r1Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  rY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  cAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Curve25519Point,
       b_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Curve25519Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  cY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
}

export type ProvableCircuits<PS> = {
  jAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint,
       b_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jNeg(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  jY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  jConstruct(context: __compactRuntime.CircuitContext<PS>,
             x_0: bigint,
             y_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jHashToCurve(context: __compactRuntime.CircuitContext<PS>, x_0: Uint8Array): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jHashToCurveStruct(context: __compactRuntime.CircuitContext<PS>,
                     x_0: [bigint, __compactRuntime.JubjubPoint, bigint]): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMulField(context: __compactRuntime.CircuitContext<PS>,
            a_0: __compactRuntime.JubjubPoint,
            s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jCombo(context: __compactRuntime.CircuitContext<PS>,
         a_0: __compactRuntime.JubjubPoint,
         b_0: __compactRuntime.JubjubPoint,
         s_0: bigint,
         t_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  kAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256k1Point,
       b_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256k1Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  kY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  rAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256r1Point,
       b_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256r1Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  rY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  cAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Curve25519Point,
       b_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Curve25519Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  cY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
}

export type PureCircuits = {
}

export type Circuits<PS> = {
  jAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint,
       b_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jNeg(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  jY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.JubjubPoint): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  jConstruct(context: __compactRuntime.CircuitContext<PS>,
             x_0: bigint,
             y_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jHashToCurve(context: __compactRuntime.CircuitContext<PS>, x_0: Uint8Array): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jHashToCurveStruct(context: __compactRuntime.CircuitContext<PS>,
                     x_0: [bigint, __compactRuntime.JubjubPoint, bigint]): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jMulField(context: __compactRuntime.CircuitContext<PS>,
            a_0: __compactRuntime.JubjubPoint,
            s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  jCombo(context: __compactRuntime.CircuitContext<PS>,
         a_0: __compactRuntime.JubjubPoint,
         b_0: __compactRuntime.JubjubPoint,
         s_0: bigint,
         t_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.JubjubPoint>>;
  kAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256k1Point,
       b_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256k1Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256k1Point>>;
  kX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  kY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  rAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256r1Point,
       b_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Secp256r1Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Secp256r1Point>>;
  rX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  rY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Secp256r1Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  cAdd(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Curve25519Point,
       b_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cMul(context: __compactRuntime.CircuitContext<PS>,
       a_0: __compactRuntime.Curve25519Point,
       s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cMulGen(context: __compactRuntime.CircuitContext<PS>, s_0: bigint): Promise<__compactRuntime.CircuitResults<PS, __compactRuntime.Curve25519Point>>;
  cX(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
  cY(context: __compactRuntime.CircuitContext<PS>,
     a_0: __compactRuntime.Curve25519Point): Promise<__compactRuntime.CircuitResults<PS, bigint>>;
}

export type Ledger = {
  readonly jp: __compactRuntime.JubjubPoint;
  readonly kp: __compactRuntime.Secp256k1Point;
  readonly rp: __compactRuntime.Secp256r1Point;
  readonly cp: __compactRuntime.Curve25519Point;
  readonly f: bigint;
  readonly kb: bigint;
  readonly rb: bigint;
  readonly cb: bigint;
}

export declare class Contract<PS = any, W extends Witnesses<PS> = Witnesses<PS>> {
  witnesses: W;
  circuits: Circuits<PS>;
  impureCircuits: ImpureCircuits<PS>;
  provableCircuits: ProvableCircuits<PS>;
  constructor(witnesses: W);
  initialState(context: __compactRuntime.ConstructorContext<PS>): Promise<__compactRuntime.ConstructorResult<PS>>;
}

export declare function ledger(state: __compactRuntime.StateValue | __compactRuntime.ChargedState): Ledger;
export declare const pureCircuits: PureCircuits;
export declare const expectedVk: Record<string, string>;
export declare const circuitSignatures: __compactRuntime.CircuitSignatures;
export declare const declaredInterfaces: __compactRuntime.DeclaredInterfaces;
