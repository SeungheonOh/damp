import type * as __compactRuntime from '@midnight-ntwrk/compact-runtime';

export type Witnesses<PS> = {
}

export type ImpureCircuits<PS> = {
  verifyArg(context: __compactRuntime.CircuitContext<PS>,
            msgHash_0: Uint8Array,
            sig_0: { r: bigint, s: bigint },
            key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, boolean>>;
  verifyLedger(context: __compactRuntime.CircuitContext<PS>,
               msgHash_0: Uint8Array,
               sig_0: { r: bigint, s: bigint }): Promise<__compactRuntime.CircuitResults<PS, []>>;
  setKey(context: __compactRuntime.CircuitContext<PS>,
         key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, []>>;
  ethAddress(context: __compactRuntime.CircuitContext<PS>,
             key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, Uint8Array>>;
}

export type ProvableCircuits<PS> = {
  verifyArg(context: __compactRuntime.CircuitContext<PS>,
            msgHash_0: Uint8Array,
            sig_0: { r: bigint, s: bigint },
            key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, boolean>>;
  verifyLedger(context: __compactRuntime.CircuitContext<PS>,
               msgHash_0: Uint8Array,
               sig_0: { r: bigint, s: bigint }): Promise<__compactRuntime.CircuitResults<PS, []>>;
  setKey(context: __compactRuntime.CircuitContext<PS>,
         key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, []>>;
  ethAddress(context: __compactRuntime.CircuitContext<PS>,
             key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, Uint8Array>>;
}

export type PureCircuits = {
}

export type Circuits<PS> = {
  verifyArg(context: __compactRuntime.CircuitContext<PS>,
            msgHash_0: Uint8Array,
            sig_0: { r: bigint, s: bigint },
            key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, boolean>>;
  verifyLedger(context: __compactRuntime.CircuitContext<PS>,
               msgHash_0: Uint8Array,
               sig_0: { r: bigint, s: bigint }): Promise<__compactRuntime.CircuitResults<PS, []>>;
  setKey(context: __compactRuntime.CircuitContext<PS>,
         key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, []>>;
  ethAddress(context: __compactRuntime.CircuitContext<PS>,
             key_0: __compactRuntime.Secp256k1Point): Promise<__compactRuntime.CircuitResults<PS, Uint8Array>>;
}

export type Ledger = {
  readonly pk: __compactRuntime.Secp256k1Point;
  readonly ok: boolean;
  readonly addr: Uint8Array;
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
