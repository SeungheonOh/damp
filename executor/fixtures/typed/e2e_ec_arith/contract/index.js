import * as __compactRuntime from '@midnight-ntwrk/compact-runtime';
__compactRuntime.checkRuntimeVersion('0.21.0');

const _descriptor_0 = __compactRuntime.CompactTypeCurve25519Base;

const _descriptor_1 = __compactRuntime.CompactTypeCurve25519Point;

const _descriptor_2 = __compactRuntime.CompactTypeCurve25519Scalar;

const _descriptor_3 = __compactRuntime.CompactTypeSecp256r1Base;

const _descriptor_4 = __compactRuntime.CompactTypeSecp256r1Point;

const _descriptor_5 = __compactRuntime.CompactTypeSecp256r1Scalar;

const _descriptor_6 = __compactRuntime.CompactTypeSecp256k1Base;

const _descriptor_7 = __compactRuntime.CompactTypeSecp256k1Point;

const _descriptor_8 = __compactRuntime.CompactTypeSecp256k1Scalar;

const _descriptor_9 = __compactRuntime.CompactTypeJubjubPoint;

const _descriptor_10 = __compactRuntime.CompactTypeJubjubScalar;

const _descriptor_11 = __compactRuntime.CompactTypeField;

class _tuple_0 {
  alignment() {
    return _descriptor_11.alignment().concat(_descriptor_9.alignment().concat(_descriptor_8.alignment()));
  }
  fromValue(value_0) {
    return [
      _descriptor_11.fromValue(value_0),
      _descriptor_9.fromValue(value_0),
      _descriptor_8.fromValue(value_0)
    ]
  }
  toValue(value_0) {
    return _descriptor_11.toValue(value_0[0]).concat(_descriptor_9.toValue(value_0[1]).concat(_descriptor_8.toValue(value_0[2])));
  }
}

const _descriptor_12 = new _tuple_0();

const _descriptor_13 = new __compactRuntime.CompactTypeBytes(32);

const _descriptor_14 = new __compactRuntime.CompactTypeUnsignedInteger(18446744073709551615n, 8);

const _descriptor_15 = __compactRuntime.CompactTypeBoolean;

class _Either_0 {
  alignment() {
    return _descriptor_15.alignment().concat(_descriptor_13.alignment().concat(_descriptor_13.alignment()));
  }
  fromValue(value_0) {
    return {
      is_left: _descriptor_15.fromValue(value_0),
      left: _descriptor_13.fromValue(value_0),
      right: _descriptor_13.fromValue(value_0)
    }
  }
  toValue(value_0) {
    return _descriptor_15.toValue(value_0.is_left).concat(_descriptor_13.toValue(value_0.left).concat(_descriptor_13.toValue(value_0.right)));
  }
}

const _descriptor_16 = new _Either_0();

const _descriptor_17 = new __compactRuntime.CompactTypeUnsignedInteger(340282366920938463463374607431768211455n, 16);

class _ContractAddress_0 {
  alignment() {
    return _descriptor_13.alignment();
  }
  fromValue(value_0) {
    return {
      bytes: _descriptor_13.fromValue(value_0)
    }
  }
  toValue(value_0) {
    return _descriptor_13.toValue(value_0.bytes);
  }
}

const _descriptor_18 = new _ContractAddress_0();

class _UserAddress_0 {
  alignment() {
    return _descriptor_13.alignment();
  }
  fromValue(value_0) {
    return {
      bytes: _descriptor_13.fromValue(value_0)
    }
  }
  toValue(value_0) {
    return _descriptor_13.toValue(value_0.bytes);
  }
}

const _descriptor_19 = new _UserAddress_0();

class _Either_1 {
  alignment() {
    return _descriptor_15.alignment().concat(_descriptor_18.alignment().concat(_descriptor_19.alignment()));
  }
  fromValue(value_0) {
    return {
      is_left: _descriptor_15.fromValue(value_0),
      left: _descriptor_18.fromValue(value_0),
      right: _descriptor_19.fromValue(value_0)
    }
  }
  toValue(value_0) {
    return _descriptor_15.toValue(value_0.is_left).concat(_descriptor_18.toValue(value_0.left).concat(_descriptor_19.toValue(value_0.right)));
  }
}

const _descriptor_20 = new _Either_1();

class _Maybe_0 {
  alignment() {
    return _descriptor_15.alignment().concat(_descriptor_20.alignment());
  }
  fromValue(value_0) {
    return {
      is_some: _descriptor_15.fromValue(value_0),
      value: _descriptor_20.fromValue(value_0)
    }
  }
  toValue(value_0) {
    return _descriptor_15.toValue(value_0.is_some).concat(_descriptor_20.toValue(value_0.value));
  }
}

const _descriptor_21 = new _Maybe_0();

const _descriptor_22 = new __compactRuntime.CompactTypeUnsignedInteger(255n, 1);

const _descriptor_23 = new __compactRuntime.CompactTypeUnsignedInteger(4294967295n, 4);

export class Contract {
  witnesses;
  constructor(...args_0) {
    if (args_0.length !== 1) {
      throw new __compactRuntime.CompactError(`Contract constructor: expected 1 argument, received ${args_0.length}`);
    }
    const witnesses_0 = args_0[0];
    if (typeof(witnesses_0) !== 'object') {
      throw new __compactRuntime.CompactError('first (witnesses) argument to Contract constructor is not an object');
    }
    this.witnesses = witnesses_0;
    this.circuits = {
      jAdd: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`jAdd: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const b_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jAdd',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 15 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jAdd',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 15 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        if (!(typeof(b_0.x) === 'bigint' && b_0.x >= 0n && b_0.x <= __compactRuntime.MAX_FIELD && typeof(b_0.y) === 'bigint' && b_0.y >= 0n && b_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jAdd',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 15 char 1',
                                     'JubjubPoint',
                                     b_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0).concat(_descriptor_9.toValue(b_0)),
            alignment: _descriptor_9.alignment().concat(_descriptor_9.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jAdd_0(context, partialProofData, a_0, b_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jMul: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`jMul: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const s_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jMul',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 16 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jMul',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 16 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_JUBJUB_SCALAR)) {
          __compactRuntime.typeError('jMul',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 16 char 1',
                                     'JubjubScalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0).concat(_descriptor_10.toValue(s_0)),
            alignment: _descriptor_9.alignment().concat(_descriptor_10.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jMul_0(context, partialProofData, a_0, s_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jMulGen: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`jMulGen: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const s_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jMulGen',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 17 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_JUBJUB_SCALAR)) {
          __compactRuntime.typeError('jMulGen',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 17 char 1',
                                     'JubjubScalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_10.toValue(s_0),
            alignment: _descriptor_10.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jMulGen_0(context, partialProofData, s_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jNeg: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`jNeg: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jNeg',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 18 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jNeg',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 18 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0),
            alignment: _descriptor_9.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jNeg_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jX: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`jX: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jX',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 19 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jX',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 19 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0),
            alignment: _descriptor_9.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jX_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_11.toValue(result_0), alignment: _descriptor_11.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jY: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`jY: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jY',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 20 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jY',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 20 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0),
            alignment: _descriptor_9.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jY_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_11.toValue(result_0), alignment: _descriptor_11.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jConstruct: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`jConstruct: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const x_0 = args_1[1];
        const y_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jConstruct',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 21 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(x_0) === 'bigint' && x_0 >= 0 && x_0 <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jConstruct',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 21 char 1',
                                     'Field',
                                     x_0)
        }
        if (!(typeof(y_0) === 'bigint' && y_0 >= 0 && y_0 <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jConstruct',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 21 char 1',
                                     'Field',
                                     y_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_11.toValue(x_0).concat(_descriptor_11.toValue(y_0)),
            alignment: _descriptor_11.alignment().concat(_descriptor_11.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jConstruct_0(context,
                                                  partialProofData,
                                                  x_0,
                                                  y_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jHashToCurve: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`jHashToCurve: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const x_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jHashToCurve',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 22 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(x_0.buffer instanceof ArrayBuffer && x_0.BYTES_PER_ELEMENT === 1 && x_0.length === 32)) {
          __compactRuntime.typeError('jHashToCurve',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 22 char 1',
                                     'Bytes<32>',
                                     x_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_13.toValue(x_0),
            alignment: _descriptor_13.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jHashToCurve_0(context,
                                                    partialProofData,
                                                    x_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jHashToCurveStruct: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`jHashToCurveStruct: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const x_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jHashToCurveStruct',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 23 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(Array.isArray(x_0) && x_0.length === 3  && typeof(x_0[0]) === 'bigint' && x_0[0] >= 0 && x_0[0] <= __compactRuntime.MAX_FIELD && typeof(x_0[1].x) === 'bigint' && x_0[1].x >= 0n && x_0[1].x <= __compactRuntime.MAX_FIELD && typeof(x_0[1].y) === 'bigint' && x_0[1].y >= 0n && x_0[1].y <= __compactRuntime.MAX_FIELD && typeof(x_0[2]) === 'bigint' && x_0[2] >= 0 && x_0[2] <= __compactRuntime.MAX_SECP256K1_SCALAR)) {
          __compactRuntime.typeError('jHashToCurveStruct',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 23 char 1',
                                     '[Field, JubjubPoint, Secp256k1Scalar]',
                                     x_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_12.toValue(x_0),
            alignment: _descriptor_12.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jHashToCurveStruct_0(context,
                                                          partialProofData,
                                                          x_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jMulField: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`jMulField: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const s_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jMulField',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 24 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jMulField',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 24 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jMulField',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 24 char 1',
                                     'Field',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0).concat(_descriptor_11.toValue(s_0)),
            alignment: _descriptor_9.alignment().concat(_descriptor_11.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jMulField_0(context,
                                                 partialProofData,
                                                 a_0,
                                                 s_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      jCombo: async (...args_1) => {
        if (args_1.length !== 5) {
          throw new __compactRuntime.CompactError(`jCombo: expected 5 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const b_0 = args_1[2];
        const s_0 = args_1[3];
        const t_0 = args_1[4];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('jCombo',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 25 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(a_0.x) === 'bigint' && a_0.x >= 0n && a_0.x <= __compactRuntime.MAX_FIELD && typeof(a_0.y) === 'bigint' && a_0.y >= 0n && a_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jCombo',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 25 char 1',
                                     'JubjubPoint',
                                     a_0)
        }
        if (!(typeof(b_0.x) === 'bigint' && b_0.x >= 0n && b_0.x <= __compactRuntime.MAX_FIELD && typeof(b_0.y) === 'bigint' && b_0.y >= 0n && b_0.y <= __compactRuntime.MAX_FIELD)) {
          __compactRuntime.typeError('jCombo',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 25 char 1',
                                     'JubjubPoint',
                                     b_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_JUBJUB_SCALAR)) {
          __compactRuntime.typeError('jCombo',
                                     'argument 3 (argument 4 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 25 char 1',
                                     'JubjubScalar',
                                     s_0)
        }
        if (!(typeof(t_0) === 'bigint' && t_0 >= 0 && t_0 <= __compactRuntime.MAX_JUBJUB_SCALAR)) {
          __compactRuntime.typeError('jCombo',
                                     'argument 4 (argument 5 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 25 char 1',
                                     'JubjubScalar',
                                     t_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_9.toValue(a_0).concat(_descriptor_9.toValue(b_0).concat(_descriptor_10.toValue(s_0).concat(_descriptor_10.toValue(t_0)))),
            alignment: _descriptor_9.alignment().concat(_descriptor_9.alignment().concat(_descriptor_10.alignment().concat(_descriptor_10.alignment())))
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._jCombo_0(context,
                                              partialProofData,
                                              a_0,
                                              b_0,
                                              s_0,
                                              t_0);
        partialProofData.output = { value: _descriptor_9.toValue(result_0), alignment: _descriptor_9.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      kAdd: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`kAdd: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const b_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('kAdd',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 28 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256k1Point(a_0))) {
          __compactRuntime.typeError('kAdd',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 28 char 1',
                                     'Secp256k1Point',
                                     a_0)
        }
        if (!(__compactRuntime.isValidSecp256k1Point(b_0))) {
          __compactRuntime.typeError('kAdd',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 28 char 1',
                                     'Secp256k1Point',
                                     b_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_7.toValue(a_0).concat(_descriptor_7.toValue(b_0)),
            alignment: _descriptor_7.alignment().concat(_descriptor_7.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._kAdd_0(context, partialProofData, a_0, b_0);
        partialProofData.output = { value: _descriptor_7.toValue(result_0), alignment: _descriptor_7.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      kMul: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`kMul: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const s_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('kMul',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 29 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256k1Point(a_0))) {
          __compactRuntime.typeError('kMul',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 29 char 1',
                                     'Secp256k1Point',
                                     a_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_SECP256K1_SCALAR)) {
          __compactRuntime.typeError('kMul',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 29 char 1',
                                     'Secp256k1Scalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_7.toValue(a_0).concat(_descriptor_8.toValue(s_0)),
            alignment: _descriptor_7.alignment().concat(_descriptor_8.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._kMul_0(context, partialProofData, a_0, s_0);
        partialProofData.output = { value: _descriptor_7.toValue(result_0), alignment: _descriptor_7.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      kMulGen: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`kMulGen: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const s_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('kMulGen',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 30 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_SECP256K1_SCALAR)) {
          __compactRuntime.typeError('kMulGen',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 30 char 1',
                                     'Secp256k1Scalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_8.toValue(s_0),
            alignment: _descriptor_8.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._kMulGen_0(context, partialProofData, s_0);
        partialProofData.output = { value: _descriptor_7.toValue(result_0), alignment: _descriptor_7.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      kX: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`kX: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('kX',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 31 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256k1Point(a_0))) {
          __compactRuntime.typeError('kX',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 31 char 1',
                                     'Secp256k1Point',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_7.toValue(a_0),
            alignment: _descriptor_7.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._kX_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_6.toValue(result_0), alignment: _descriptor_6.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      kY: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`kY: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('kY',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 32 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256k1Point(a_0))) {
          __compactRuntime.typeError('kY',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 32 char 1',
                                     'Secp256k1Point',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_7.toValue(a_0),
            alignment: _descriptor_7.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._kY_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_6.toValue(result_0), alignment: _descriptor_6.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      rAdd: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`rAdd: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const b_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('rAdd',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 35 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256r1Point(a_0))) {
          __compactRuntime.typeError('rAdd',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 35 char 1',
                                     'Secp256r1Point',
                                     a_0)
        }
        if (!(__compactRuntime.isValidSecp256r1Point(b_0))) {
          __compactRuntime.typeError('rAdd',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 35 char 1',
                                     'Secp256r1Point',
                                     b_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_4.toValue(a_0).concat(_descriptor_4.toValue(b_0)),
            alignment: _descriptor_4.alignment().concat(_descriptor_4.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._rAdd_0(context, partialProofData, a_0, b_0);
        partialProofData.output = { value: _descriptor_4.toValue(result_0), alignment: _descriptor_4.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      rMul: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`rMul: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const s_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('rMul',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 36 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256r1Point(a_0))) {
          __compactRuntime.typeError('rMul',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 36 char 1',
                                     'Secp256r1Point',
                                     a_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_SECP256R1_SCALAR)) {
          __compactRuntime.typeError('rMul',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 36 char 1',
                                     'Secp256r1Scalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_4.toValue(a_0).concat(_descriptor_5.toValue(s_0)),
            alignment: _descriptor_4.alignment().concat(_descriptor_5.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._rMul_0(context, partialProofData, a_0, s_0);
        partialProofData.output = { value: _descriptor_4.toValue(result_0), alignment: _descriptor_4.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      rMulGen: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`rMulGen: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const s_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('rMulGen',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 37 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_SECP256R1_SCALAR)) {
          __compactRuntime.typeError('rMulGen',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 37 char 1',
                                     'Secp256r1Scalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_5.toValue(s_0),
            alignment: _descriptor_5.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._rMulGen_0(context, partialProofData, s_0);
        partialProofData.output = { value: _descriptor_4.toValue(result_0), alignment: _descriptor_4.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      rX: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`rX: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('rX',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 38 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256r1Point(a_0))) {
          __compactRuntime.typeError('rX',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 38 char 1',
                                     'Secp256r1Point',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_4.toValue(a_0),
            alignment: _descriptor_4.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._rX_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_3.toValue(result_0), alignment: _descriptor_3.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      rY: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`rY: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('rY',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 39 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidSecp256r1Point(a_0))) {
          __compactRuntime.typeError('rY',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 39 char 1',
                                     'Secp256r1Point',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_4.toValue(a_0),
            alignment: _descriptor_4.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._rY_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_3.toValue(result_0), alignment: _descriptor_3.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      cAdd: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`cAdd: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const b_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('cAdd',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 42 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidCurve25519Point(a_0))) {
          __compactRuntime.typeError('cAdd',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 42 char 1',
                                     'Curve25519Point',
                                     a_0)
        }
        if (!(__compactRuntime.isValidCurve25519Point(b_0))) {
          __compactRuntime.typeError('cAdd',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 42 char 1',
                                     'Curve25519Point',
                                     b_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_1.toValue(a_0).concat(_descriptor_1.toValue(b_0)),
            alignment: _descriptor_1.alignment().concat(_descriptor_1.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._cAdd_0(context, partialProofData, a_0, b_0);
        partialProofData.output = { value: _descriptor_1.toValue(result_0), alignment: _descriptor_1.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      cMul: async (...args_1) => {
        if (args_1.length !== 3) {
          throw new __compactRuntime.CompactError(`cMul: expected 3 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        const s_0 = args_1[2];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('cMul',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 43 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidCurve25519Point(a_0))) {
          __compactRuntime.typeError('cMul',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 43 char 1',
                                     'Curve25519Point',
                                     a_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_CURVE25519_SCALAR)) {
          __compactRuntime.typeError('cMul',
                                     'argument 2 (argument 3 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 43 char 1',
                                     'Curve25519Scalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_1.toValue(a_0).concat(_descriptor_2.toValue(s_0)),
            alignment: _descriptor_1.alignment().concat(_descriptor_2.alignment())
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._cMul_0(context, partialProofData, a_0, s_0);
        partialProofData.output = { value: _descriptor_1.toValue(result_0), alignment: _descriptor_1.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      cMulGen: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`cMulGen: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const s_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('cMulGen',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 44 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(typeof(s_0) === 'bigint' && s_0 >= 0 && s_0 <= __compactRuntime.MAX_CURVE25519_SCALAR)) {
          __compactRuntime.typeError('cMulGen',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 44 char 1',
                                     'Curve25519Scalar',
                                     s_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_2.toValue(s_0),
            alignment: _descriptor_2.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._cMulGen_0(context, partialProofData, s_0);
        partialProofData.output = { value: _descriptor_1.toValue(result_0), alignment: _descriptor_1.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      cX: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`cX: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('cX',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 45 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidCurve25519Point(a_0))) {
          __compactRuntime.typeError('cX',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 45 char 1',
                                     'Curve25519Point',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_1.toValue(a_0),
            alignment: _descriptor_1.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._cX_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_0.toValue(result_0), alignment: _descriptor_0.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      },
      cY: async (...args_1) => {
        if (args_1.length !== 2) {
          throw new __compactRuntime.CompactError(`cY: expected 2 arguments (as invoked from Typescript), received ${args_1.length}`);
        }
        const contextOrig_0 = args_1[0];
        const a_0 = args_1[1];
        if (!(typeof(contextOrig_0) === 'object' && contextOrig_0.callContext.currentQueryContext != undefined)) {
          __compactRuntime.typeError('cY',
                                     'argument 1 (as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 46 char 1',
                                     'CircuitContext',
                                     contextOrig_0)
        }
        if (!(__compactRuntime.isValidCurve25519Point(a_0))) {
          __compactRuntime.typeError('cY',
                                     'argument 1 (argument 2 as invoked from Typescript)',
                                     'e2e_ec_arith.compact line 46 char 1',
                                     'Curve25519Point',
                                     a_0)
        }
        const context = __compactRuntime.copyCircuitContext(contextOrig_0);
        const partialProofData = {
          input: {
            value: _descriptor_1.toValue(a_0),
            alignment: _descriptor_1.alignment()
          },
          output: undefined,
          publicTranscript: [],
          privateTranscriptOutputs: []
        };
        const result_0 = await this._cY_0(context, partialProofData, a_0);
        partialProofData.output = { value: _descriptor_0.toValue(result_0), alignment: _descriptor_0.alignment() };
        __compactRuntime.finalizeCallProofData(context, partialProofData);
        return { result: result_0, context: context, gasCost: context.callContext.currentGasCost };
      }
    };
    this.impureCircuits = {
      jAdd: this.circuits.jAdd,
      jMul: this.circuits.jMul,
      jMulGen: this.circuits.jMulGen,
      jNeg: this.circuits.jNeg,
      jX: this.circuits.jX,
      jY: this.circuits.jY,
      jConstruct: this.circuits.jConstruct,
      jHashToCurve: this.circuits.jHashToCurve,
      jHashToCurveStruct: this.circuits.jHashToCurveStruct,
      jMulField: this.circuits.jMulField,
      jCombo: this.circuits.jCombo,
      kAdd: this.circuits.kAdd,
      kMul: this.circuits.kMul,
      kMulGen: this.circuits.kMulGen,
      kX: this.circuits.kX,
      kY: this.circuits.kY,
      rAdd: this.circuits.rAdd,
      rMul: this.circuits.rMul,
      rMulGen: this.circuits.rMulGen,
      rX: this.circuits.rX,
      rY: this.circuits.rY,
      cAdd: this.circuits.cAdd,
      cMul: this.circuits.cMul,
      cMulGen: this.circuits.cMulGen,
      cX: this.circuits.cX,
      cY: this.circuits.cY
    };
    this.provableCircuits = {
      jAdd: this.circuits.jAdd,
      jMul: this.circuits.jMul,
      jMulGen: this.circuits.jMulGen,
      jNeg: this.circuits.jNeg,
      jX: this.circuits.jX,
      jY: this.circuits.jY,
      jConstruct: this.circuits.jConstruct,
      jHashToCurve: this.circuits.jHashToCurve,
      jHashToCurveStruct: this.circuits.jHashToCurveStruct,
      jMulField: this.circuits.jMulField,
      jCombo: this.circuits.jCombo,
      kAdd: this.circuits.kAdd,
      kMul: this.circuits.kMul,
      kMulGen: this.circuits.kMulGen,
      kX: this.circuits.kX,
      kY: this.circuits.kY,
      rAdd: this.circuits.rAdd,
      rMul: this.circuits.rMul,
      rMulGen: this.circuits.rMulGen,
      rX: this.circuits.rX,
      rY: this.circuits.rY,
      cAdd: this.circuits.cAdd,
      cMul: this.circuits.cMul,
      cMulGen: this.circuits.cMulGen,
      cX: this.circuits.cX,
      cY: this.circuits.cY
    };
  }
  async initialState(...args_0) {
    if (args_0.length !== 1) {
      throw new __compactRuntime.CompactError(`Contract state constructor: expected 1 argument (as invoked from Typescript), received ${args_0.length}`);
    }
    const constructorContext_0 = args_0[0];
    if (typeof(constructorContext_0) !== 'object') {
      throw new __compactRuntime.CompactError(`Contract state constructor: expected 'constructorContext' in argument 1 (as invoked from Typescript) to be an object`);
    }
    if (!('initialZswapLocalState' in constructorContext_0)) {
      throw new __compactRuntime.CompactError(`Contract state constructor: expected 'initialZswapLocalState' in argument 1 (as invoked from Typescript)`);
    }
    if (typeof(constructorContext_0.initialZswapLocalState) !== 'object') {
      throw new __compactRuntime.CompactError(`Contract state constructor: expected 'initialZswapLocalState' in argument 1 (as invoked from Typescript) to be an object`);
    }
    const state_0 = new __compactRuntime.ContractState();
    let stateValue_0 = __compactRuntime.StateValue.newArray();
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    stateValue_0 = stateValue_0.arrayPush(__compactRuntime.StateValue.newNull());
    state_0.data = new __compactRuntime.ChargedState(stateValue_0);
    state_0.setOperation('jAdd', new __compactRuntime.ContractOperation());
    state_0.setOperation('jMul', new __compactRuntime.ContractOperation());
    state_0.setOperation('jMulGen', new __compactRuntime.ContractOperation());
    state_0.setOperation('jNeg', new __compactRuntime.ContractOperation());
    state_0.setOperation('jX', new __compactRuntime.ContractOperation());
    state_0.setOperation('jY', new __compactRuntime.ContractOperation());
    state_0.setOperation('jConstruct', new __compactRuntime.ContractOperation());
    state_0.setOperation('jHashToCurve', new __compactRuntime.ContractOperation());
    state_0.setOperation('jHashToCurveStruct', new __compactRuntime.ContractOperation());
    state_0.setOperation('jMulField', new __compactRuntime.ContractOperation());
    state_0.setOperation('jCombo', new __compactRuntime.ContractOperation());
    state_0.setOperation('kAdd', new __compactRuntime.ContractOperation());
    state_0.setOperation('kMul', new __compactRuntime.ContractOperation());
    state_0.setOperation('kMulGen', new __compactRuntime.ContractOperation());
    state_0.setOperation('kX', new __compactRuntime.ContractOperation());
    state_0.setOperation('kY', new __compactRuntime.ContractOperation());
    state_0.setOperation('rAdd', new __compactRuntime.ContractOperation());
    state_0.setOperation('rMul', new __compactRuntime.ContractOperation());
    state_0.setOperation('rMulGen', new __compactRuntime.ContractOperation());
    state_0.setOperation('rX', new __compactRuntime.ContractOperation());
    state_0.setOperation('rY', new __compactRuntime.ContractOperation());
    state_0.setOperation('cAdd', new __compactRuntime.ContractOperation());
    state_0.setOperation('cMul', new __compactRuntime.ContractOperation());
    state_0.setOperation('cMulGen', new __compactRuntime.ContractOperation());
    state_0.setOperation('cX', new __compactRuntime.ContractOperation());
    state_0.setOperation('cY', new __compactRuntime.ContractOperation());
    const context = __compactRuntime.createCircuitContext({circuitId: 'constructor', contractAddress: __compactRuntime.dummyContractAddress(), coinPublicKeyOrZswapState: constructorContext_0.initialZswapLocalState.coinPublicKey, contractState: state_0.data, privateState: constructorContext_0.initialPrivateState});
    const partialProofData = {
      input: { value: [], alignment: [] },
      output: undefined,
      publicTranscript: [],
      privateTranscriptOutputs: []
    };
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(({x: 0n, y: 1n})),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(1n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_7.toValue(({x: 0n, y: 0n, identity: true})),
                                                                                              alignment: _descriptor_7.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(2n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_4.toValue(({x: 0n, y: 0n, identity: true})),
                                                                                              alignment: _descriptor_4.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(3n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_1.toValue(({x: 0n, y: 1n})),
                                                                                              alignment: _descriptor_1.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(4n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_11.toValue(0n),
                                                                                              alignment: _descriptor_11.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(5n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_6.toValue(0n),
                                                                                              alignment: _descriptor_6.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(6n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_3.toValue(0n),
                                                                                              alignment: _descriptor_3.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(7n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_0.toValue(0n),
                                                                                              alignment: _descriptor_0.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    state_0.data = new __compactRuntime.ChargedState(context.callContext.currentQueryContext.state.state);
    return {
      currentContractState: state_0,
      currentPrivateState: context.callContext.currentPrivateState,
      currentZswapLocalState: context.callContext.currentZswapLocalState
    }
  }
  _jubjubPointX_0(pt_0) {
    const result_0 = __compactRuntime.jubjubPointX(pt_0);
    return result_0;
  }
  _jubjubPointY_0(pt_0) {
    const result_0 = __compactRuntime.jubjubPointY(pt_0);
    return result_0;
  }
  _ecAdd_0(a_0, b_0) {
    const result_0 = __compactRuntime.ecAdd(a_0, b_0);
    return result_0;
  }
  _ecNeg_0(a_0) {
    const result_0 = __compactRuntime.ecNeg(a_0);
    return result_0;
  }
  _ecMul_0(a_0, b_0) {
    const result_0 = __compactRuntime.ecMul(a_0, b_0);
    return result_0;
  }
  _ecMulGenerator_0(b_0) {
    const result_0 = __compactRuntime.ecMulGenerator(b_0);
    return result_0;
  }
  _hashToCurve_0(value_0) {
    const result_0 = __compactRuntime.hashToCurve(_descriptor_13, value_0);
    return result_0;
  }
  _hashToCurve_1(value_0) {
    const result_0 = __compactRuntime.hashToCurve(_descriptor_12, value_0);
    return result_0;
  }
  _constructJubjubPoint_0(x_0, y_0) {
    const result_0 = __compactRuntime.constructJubjubPoint(x_0, y_0);
    return result_0;
  }
  _secp256k1PointX_0(pt_0) {
    const result_0 = __compactRuntime.secp256k1PointX(pt_0);
    return result_0;
  }
  _secp256k1PointY_0(pt_0) {
    const result_0 = __compactRuntime.secp256k1PointY(pt_0);
    return result_0;
  }
  _ecAdd_1(a_0, b_0) {
    const result_0 = __compactRuntime.secp256k1Add(a_0, b_0);
    return result_0;
  }
  _ecMul_1(a_0, b_0) {
    const result_0 = __compactRuntime.secp256k1Mul(a_0, b_0);
    return result_0;
  }
  _ecMulGenerator_1(b_0) {
    const result_0 = __compactRuntime.secp256k1MulGenerator(b_0);
    return result_0;
  }
  _secp256r1PointX_0(pt_0) {
    const result_0 = __compactRuntime.secp256r1PointX(pt_0);
    return result_0;
  }
  _secp256r1PointY_0(pt_0) {
    const result_0 = __compactRuntime.secp256r1PointY(pt_0);
    return result_0;
  }
  _ecAdd_2(a_0, b_0) {
    const result_0 = __compactRuntime.secp256r1Add(a_0, b_0);
    return result_0;
  }
  _ecMul_2(a_0, b_0) {
    const result_0 = __compactRuntime.secp256r1Mul(a_0, b_0);
    return result_0;
  }
  _ecMulGenerator_2(b_0) {
    const result_0 = __compactRuntime.secp256r1MulGenerator(b_0);
    return result_0;
  }
  _curve25519PointX_0(pt_0) {
    const result_0 = __compactRuntime.curve25519PointX(pt_0);
    return result_0;
  }
  _curve25519PointY_0(pt_0) {
    const result_0 = __compactRuntime.curve25519PointY(pt_0);
    return result_0;
  }
  _ecAdd_3(a_0, b_0) {
    const result_0 = __compactRuntime.curve25519Add(a_0, b_0);
    return result_0;
  }
  _ecMul_3(a_0, b_0) {
    const result_0 = __compactRuntime.curve25519Mul(a_0, b_0);
    return result_0;
  }
  _ecMulGenerator_3(b_0) {
    const result_0 = __compactRuntime.curve25519MulGenerator(b_0);
    return result_0;
  }
  async _jAdd_0(context, partialProofData, a_0, b_0) {
    const r_0 = this._ecAdd_0(a_0, b_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jMul_0(context, partialProofData, a_0, s_0) {
    const r_0 = this._ecMul_0(a_0, s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jMulGen_0(context, partialProofData, s_0) {
    const r_0 = this._ecMulGenerator_0(s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jNeg_0(context, partialProofData, a_0) {
    const r_0 = this._ecNeg_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jX_0(context, partialProofData, a_0) {
    const r_0 = this._jubjubPointX_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(4n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_11.toValue(r_0),
                                                                                              alignment: _descriptor_11.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jY_0(context, partialProofData, a_0) {
    const r_0 = this._jubjubPointY_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(4n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_11.toValue(r_0),
                                                                                              alignment: _descriptor_11.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jConstruct_0(context, partialProofData, x_0, y_0) {
    const r_0 = this._constructJubjubPoint_0(x_0, y_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jHashToCurve_0(context, partialProofData, x_0) {
    const r_0 = this._hashToCurve_0(x_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jHashToCurveStruct_0(context, partialProofData, x_0) {
    const r_0 = this._hashToCurve_1(x_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jMulField_0(context, partialProofData, a_0, s_0) {
    const r_0 = this._ecMul_0(a_0,
                              __compactRuntime.convertNumericToJubjubScalar(s_0));
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _jCombo_0(context, partialProofData, a_0, b_0, s_0, t_0) {
    const r_0 = this._ecAdd_0(this._ecMul_0(a_0, s_0),
                              this._ecAdd_0(this._ecMulGenerator_0(t_0),
                                            this._ecNeg_0(b_0)));
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(0n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_9.toValue(r_0),
                                                                                              alignment: _descriptor_9.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _kAdd_0(context, partialProofData, a_0, b_0) {
    const r_0 = this._ecAdd_1(a_0, b_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(1n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_7.toValue(r_0),
                                                                                              alignment: _descriptor_7.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _kMul_0(context, partialProofData, a_0, s_0) {
    const r_0 = this._ecMul_1(a_0, s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(1n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_7.toValue(r_0),
                                                                                              alignment: _descriptor_7.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _kMulGen_0(context, partialProofData, s_0) {
    const r_0 = this._ecMulGenerator_1(s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(1n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_7.toValue(r_0),
                                                                                              alignment: _descriptor_7.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _kX_0(context, partialProofData, a_0) {
    const r_0 = this._secp256k1PointX_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(5n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_6.toValue(r_0),
                                                                                              alignment: _descriptor_6.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _kY_0(context, partialProofData, a_0) {
    const r_0 = this._secp256k1PointY_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(5n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_6.toValue(r_0),
                                                                                              alignment: _descriptor_6.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _rAdd_0(context, partialProofData, a_0, b_0) {
    const r_0 = this._ecAdd_2(a_0, b_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(2n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_4.toValue(r_0),
                                                                                              alignment: _descriptor_4.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _rMul_0(context, partialProofData, a_0, s_0) {
    const r_0 = this._ecMul_2(a_0, s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(2n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_4.toValue(r_0),
                                                                                              alignment: _descriptor_4.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _rMulGen_0(context, partialProofData, s_0) {
    const r_0 = this._ecMulGenerator_2(s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(2n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_4.toValue(r_0),
                                                                                              alignment: _descriptor_4.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _rX_0(context, partialProofData, a_0) {
    const r_0 = this._secp256r1PointX_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(6n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_3.toValue(r_0),
                                                                                              alignment: _descriptor_3.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _rY_0(context, partialProofData, a_0) {
    const r_0 = this._secp256r1PointY_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(6n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_3.toValue(r_0),
                                                                                              alignment: _descriptor_3.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _cAdd_0(context, partialProofData, a_0, b_0) {
    const r_0 = this._ecAdd_3(a_0, b_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(3n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_1.toValue(r_0),
                                                                                              alignment: _descriptor_1.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _cMul_0(context, partialProofData, a_0, s_0) {
    const r_0 = this._ecMul_3(a_0, s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(3n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_1.toValue(r_0),
                                                                                              alignment: _descriptor_1.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _cMulGen_0(context, partialProofData, s_0) {
    const r_0 = this._ecMulGenerator_3(s_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(3n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_1.toValue(r_0),
                                                                                              alignment: _descriptor_1.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _cX_0(context, partialProofData, a_0) {
    const r_0 = this._curve25519PointX_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(7n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_0.toValue(r_0),
                                                                                              alignment: _descriptor_0.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
  async _cY_0(context, partialProofData, a_0) {
    const r_0 = this._curve25519PointY_0(a_0);
    __compactRuntime.queryLedgerState(context,
                                      partialProofData,
                                      [
                                       { push: { storage: false,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_22.toValue(7n),
                                                                                              alignment: _descriptor_22.alignment() }).encode() } },
                                       { push: { storage: true,
                                                 value: __compactRuntime.StateValue.newCell({ value: _descriptor_0.toValue(r_0),
                                                                                              alignment: _descriptor_0.alignment() }).encode() } },
                                       { ins: { cached: false, n: 1 } }]);
    return r_0;
  }
}
export function ledger(stateOrChargedState) {
  const state = stateOrChargedState instanceof __compactRuntime.StateValue ? stateOrChargedState : stateOrChargedState.state;
  const chargedState = stateOrChargedState instanceof __compactRuntime.StateValue ? new __compactRuntime.ChargedState(stateOrChargedState) : stateOrChargedState;
  const context = {
    callContext: { currentQueryContext: new __compactRuntime.QueryContext(chargedState, __compactRuntime.dummyContractAddress()), currentGasCost: __compactRuntime.emptyRunningCost() },
    costModel: __compactRuntime.CostModel.initialCostModel()
  };
  const partialProofData = {
    input: { value: [], alignment: [] },
    output: undefined,
    publicTranscript: [],
    privateTranscriptOutputs: []
  };
  return {
    get jp() {
      return _descriptor_9.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(0n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    },
    get kp() {
      return _descriptor_7.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(1n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    },
    get rp() {
      return _descriptor_4.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(2n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    },
    get cp() {
      return _descriptor_1.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(3n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    },
    get f() {
      return _descriptor_11.fromValue(__compactRuntime.queryLedgerState(context,
                                                                        partialProofData,
                                                                        [
                                                                         { dup: { n: 0 } },
                                                                         { idx: { cached: false,
                                                                                  pushPath: false,
                                                                                  path: [
                                                                                         { tag: 'value',
                                                                                           value: { value: _descriptor_22.toValue(4n),
                                                                                                    alignment: _descriptor_22.alignment() } }] } },
                                                                         { popeq: { cached: false,
                                                                                    result: undefined } }]).value);
    },
    get kb() {
      return _descriptor_6.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(5n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    },
    get rb() {
      return _descriptor_3.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(6n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    },
    get cb() {
      return _descriptor_0.fromValue(__compactRuntime.queryLedgerState(context,
                                                                       partialProofData,
                                                                       [
                                                                        { dup: { n: 0 } },
                                                                        { idx: { cached: false,
                                                                                 pushPath: false,
                                                                                 path: [
                                                                                        { tag: 'value',
                                                                                          value: { value: _descriptor_22.toValue(7n),
                                                                                                   alignment: _descriptor_22.alignment() } }] } },
                                                                        { popeq: { cached: false,
                                                                                   result: undefined } }]).value);
    }
  };
}
const _emptyContext = {
  callContext: { currentQueryContext: new __compactRuntime.QueryContext(new __compactRuntime.ContractState().data, __compactRuntime.dummyContractAddress()), currentGasCost: __compactRuntime.emptyRunningCost() }
};
const _dummyContract = new Contract({ });
export const pureCircuits = {};
export const expectedVk = {};

export const circuitSignatures = {
  'jAdd': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}, {tag: 'JubjubPoint'}], resultType: {tag: 'JubjubPoint'}},
  'jMul': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}, {tag: 'JubjubScalar'}], resultType: {tag: 'JubjubPoint'}},
  'jMulGen': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubScalar'}], resultType: {tag: 'JubjubPoint'}},
  'jNeg': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}], resultType: {tag: 'JubjubPoint'}},
  'jX': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}], resultType: {tag: 'Field'}},
  'jY': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}], resultType: {tag: 'Field'}},
  'jConstruct': {pure: false, provable: true, argumentTypes: [{tag: 'Field'}, {tag: 'Field'}], resultType: {tag: 'JubjubPoint'}},
  'jHashToCurve': {pure: false, provable: true, argumentTypes: [{tag: 'Bytes', length: 32}], resultType: {tag: 'JubjubPoint'}},
  'jHashToCurveStruct': {pure: false, provable: true, argumentTypes: [{tag: 'Tuple', types: [{tag: 'Field'}, {tag: 'JubjubPoint'}, {tag: 'Secp256k1Scalar'}]}], resultType: {tag: 'JubjubPoint'}},
  'jMulField': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}, {tag: 'Field'}], resultType: {tag: 'JubjubPoint'}},
  'jCombo': {pure: false, provable: true, argumentTypes: [{tag: 'JubjubPoint'}, {tag: 'JubjubPoint'}, {tag: 'JubjubScalar'}, {tag: 'JubjubScalar'}], resultType: {tag: 'JubjubPoint'}},
  'kAdd': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256k1Point'}, {tag: 'Secp256k1Point'}], resultType: {tag: 'Secp256k1Point'}},
  'kMul': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256k1Point'}, {tag: 'Secp256k1Scalar'}], resultType: {tag: 'Secp256k1Point'}},
  'kMulGen': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256k1Scalar'}], resultType: {tag: 'Secp256k1Point'}},
  'kX': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256k1Point'}], resultType: {tag: 'Secp256k1Base'}},
  'kY': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256k1Point'}], resultType: {tag: 'Secp256k1Base'}},
  'rAdd': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256r1Point'}, {tag: 'Secp256r1Point'}], resultType: {tag: 'Secp256r1Point'}},
  'rMul': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256r1Point'}, {tag: 'Secp256r1Scalar'}], resultType: {tag: 'Secp256r1Point'}},
  'rMulGen': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256r1Scalar'}], resultType: {tag: 'Secp256r1Point'}},
  'rX': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256r1Point'}], resultType: {tag: 'Secp256r1Base'}},
  'rY': {pure: false, provable: true, argumentTypes: [{tag: 'Secp256r1Point'}], resultType: {tag: 'Secp256r1Base'}},
  'cAdd': {pure: false, provable: true, argumentTypes: [{tag: 'Curve25519Point'}, {tag: 'Curve25519Point'}], resultType: {tag: 'Curve25519Point'}},
  'cMul': {pure: false, provable: true, argumentTypes: [{tag: 'Curve25519Point'}, {tag: 'Curve25519Scalar'}], resultType: {tag: 'Curve25519Point'}},
  'cMulGen': {pure: false, provable: true, argumentTypes: [{tag: 'Curve25519Scalar'}], resultType: {tag: 'Curve25519Point'}},
  'cX': {pure: false, provable: true, argumentTypes: [{tag: 'Curve25519Point'}], resultType: {tag: 'Curve25519Base'}},
  'cY': {pure: false, provable: true, argumentTypes: [{tag: 'Curve25519Point'}], resultType: {tag: 'Curve25519Base'}},
};

export const declaredInterfaces = {};

//# sourceMappingURL=index.js.map
