import Damp.Optimize.GuardSelect
import Damp.IR.LedgerCheck

namespace Examples.OptGuardSelect
open Damp.IR

private def mkC (name : String) (ins : List Input) (stmts : List Stmt) (outs : List Expr) : Circuit :=
  { name, args := [], inputs := ins, body := stmts.toArray, result := .tuple [], outputs := outs.map (·, .native) }

/-- Redundant select under bit guard (`mul` and `select`) simplifies away. -/
private def simpGuardCircuit : Circuit :=
  mkC "simpGuard"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.select (.var 0) (.var 1) (.const 0)) (.neg (.var 2)))) .zero
    , .constrain (.select (.var 0) (.const 0) (.add (.select (.var 0) (.const 0) (.var 1)) (.neg (.var 2)))) .zero ]
    [ .var 1 ]

#guard match (GuardSelect.guardSimp simpGuardCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) .zero
    , .constrain (.select (.var 0) (.const 0) (.add (.var 1) (.neg (.var 2)))) .zero ] => true
  | _ => false

/-- Complementary guarded equality constraints merge into one constraint. -/
private def mergeEqCircuit : Circuit :=
  mkC "mergeEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none },
     { name := "z", var := 3, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.select (.var 0) (.var 1) (.const 0)) (.neg (.var 3)))) .zero
    , .constrain (.select (.var 0) (.const 0) (.add (.select (.var 0) (.const 0) (.var 2)) (.neg (.var 3)))) .zero ]
    [ .var 3 ]

#guard match mergeEqCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.var 1) (.var 2)) (.neg (.var 3))) .zero ] => true
  | _ => false

/-- Opposite polarity (`select b 0 ...` then `mul b ...`) also merges cleanly. -/
private def revMergeCircuit : Circuit :=
  mkC "revMerge"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none },
     { name := "z", var := 3, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.select (.var 0) (.const 0) (.add (.var 2) (.neg (.var 3)))) .zero
    , .constrain (.mul (.var 0) (.add (.var 1) (.neg (.var 3)))) .zero ]
    [ .var 3 ]

#guard match revMergeCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.var 1) (.var 2)) (.neg (.var 3))) .zero ] => true
  | _ => false

/-- Non-boolean condition is not simplified. -/
private def nonBoolCircuit : Circuit :=
  mkC "nonBool"
    [{ name := "b", var := 0, range := none },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.mul (.var 0) (.add (.select (.var 0) (.var 1) (.const 0)) (.neg (.var 2)))) .zero ]
    [ .var 1 ]

#guard match nonBoolCircuit.guardSelect.body.toList with
  | [ .constrain (.mul (.var 0) (.add (.select (.var 0) (.var 1) (.const 0)) (.neg (.var 2)))) .zero ] => true
  | _ => false

#guard mergeEqCircuit.guardSelect.checkLedger.toBool
#guard revMergeCircuit.guardSelect.checkLedger.toBool

/-- Local span merges complementary guarded equalities even when operands are `.phash`. -/
private def localPhashMergeCircuit : Circuit :=
  mkC "localPhashMerge"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none },
     { name := "z", var := 3, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.phash false [] [.var 1]) (.neg (.var 3)))) .zero
    , .bind 4 "t" (.add (.var 1) (.const 1))
    , .constrain (.select (.var 0) (.const 0) (.add (.phash false [] [.var 2]) (.neg (.var 3)))) .zero ]
    [ .var 4 ]

#guard match localPhashMergeCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.phash false [] [.var 1]) (.phash false [] [.var 2])) (.neg (.var 3))) .zero
    , .bind 4 "t" (.add (.var 1) (.const 1)) ] => true
  | _ => false

/-- Remaining single guarded equality simplifies `mul g (a - c)` to `add (select g a c) (neg c)`. -/
private def singleMulEqCircuit : Circuit :=
  mkC "singleMulEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "z", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) .zero ]
    [ .var 1 ]

#guard match singleMulEqCircuit.simpGuardedEq.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.var 1) (.var 2)) (.neg (.var 2))) .zero ] => true
  | _ => false

/-- Remaining single guarded shift simplifies `select g 0 (a + 5)` cleanly. -/
private def singleShiftEqCircuit : Circuit :=
  mkC "singleShiftEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.select (.var 0) (.const 0) (.add (.var 1) (.const 5))) .zero ]
    [ .var 1 ]

#guard match singleShiftEqCircuit.simpGuardedEq.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.const _) (.var 1)) (.const 5)) .zero ] => true
  | _ => false

/-- `simpGuardedEqNoHash` rewrites one-sided `.phash` equalities without duplicating `.phash`,
    and leaves both-sided `.phash` equalities alone so neither hash is duplicated. -/
private def singlePhashEqCircuit : Circuit :=
  mkC "singlePhashEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "z", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.phash false [] [.var 1]) (.neg (.var 2)))) .zero ]
    [ .var 2 ]

#guard match singlePhashEqCircuit.simpGuardedEqNoHash.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.phash false [] [.var 1]) (.var 2)) (.neg (.var 2))) .zero ] => true
  | _ => false

private def bothPhashEqCircuit : Circuit :=
  mkC "bothPhashEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.phash false [] [.var 1]) (.neg (.phash false [] [.var 2])))) .zero ]
    [ .var 2 ]

#guard match bothPhashEqCircuit.simpGuardedEqNoHash.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.phash false [] [.var 1]) (.neg (.phash false [] [.var 2])))) .zero ] => true
  | _ => false

#guard localPhashMergeCircuit.guardSelect.checkLedger.toBool
#guard singleMulEqCircuit.simpGuardedEq.checkLedger.toBool
#guard singleShiftEqCircuit.simpGuardedEq.checkLedger.toBool
#guard singlePhashEqCircuit.simpGuardedEqNoHash.checkLedger.toBool

/-- `assumeBit` descends into `.eq`, `.select`, and general `select` arms. -/
private def assumeBitDeepCircuit : Circuit :=
  mkC "assumeBitDeep"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none },
     { name := "z", var := 3, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 4 "r" (.select (.var 0)
        (.eq (.select (.var 0) (.var 1) (.const 0)) (.var 3))
        (.select (.var 3) (.select (.var 0) (.const 0) (.var 2)) (.var 3))) ]
    [ .var 4 ]

#guard match (GuardSelect.guardSimp assumeBitDeepCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 4 "r" (.select (.var 0) (.eq (.var 1) (.var 3)) (.select (.var 3) (.var 2) (.var 3))) ] => true
  | _ => false

/-- Complementary select-arm equalities (`select g a 0 - c = 0`, `select g 0 b - c = 0`) merge,
    and identical complementary equalities drop the redundant `select`. -/
private def selectDiffSameCircuit : Circuit :=
  mkC "selectDiffSame"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.var 1) (.const 0)) (.neg (.select (.var 0) (.var 2) (.const 0)))) .zero
    , .constrain (.add (.select (.var 0) (.const 0) (.var 1)) (.neg (.select (.var 0) (.const 0) (.var 2)))) .zero ]
    [ .var 1 ]

#guard match selectDiffSameCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.var 1) (.neg (.var 2))) .zero ] => true
  | _ => false

/-- Complementary guarded `eq` constraints merge into a single `.eq` zero check. -/
private def cmpEqCircuit : Circuit :=
  mkC "cmpEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none },
     { name := "z", var := 3, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.eq (.var 1) (.var 3))) .zero
    , .constrain (.select (.var 0) (.const 0) (.eq (.var 2) (.var 3))) .zero ]
    [ .var 3 ]

#guard match cmpEqCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.eq (.select (.var 0) (.var 1) (.var 2)) (.var 3)) .zero ] => true
  | _ => false

/-- `guardSimp` simplifies `.witness` arguments under both direct and negated guards. -/
private def witnessGuardArgCircuit : Circuit :=
  mkC "witnessGuardArg"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .bind 3 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 0) "w1" [.select (.var 0) (.var 1) (.const 0)] [] (.prim .field)
    , .witness (.var 3) "w2" [.select (.var 0) (.const 0) (.var 2)] [] (.prim .field) ]
    [ .var 0 ]

#guard match (GuardSelect.guardSimp witnessGuardArgCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 3 "nb" _
    , .witness (.var 0) "w1" [.var 1] [] _
    , .witness (.var 3) "w2" [.var 2] [] _ ] => true
  | _ => false

/-- `assumeBit` recurses into `.divmod` and `.hash` inside guarded witness arguments. -/
private def divmodHashAssumeCircuit : Circuit :=
  mkC "divmodHashAssume"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none }]
    [ .constrain (.var 0) .bool
    , .witness (.var 0) "w" [.divmod false 248 (.hash [.select (.var 0) (.var 1) (.const 0)])] [] (.prim .field) ]
    [ .var 0 ]

#guard match (GuardSelect.guardSimp divmodHashAssumeCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .witness (.var 0) "w" [.divmod false 248 (.hash [.var 1])] [] _ ] => true
  | _ => false

/-- `asSelectDiffEq` uses `asDiffRaw` so `.add (.select ...) (.const k)` equality checks merge. -/
private def addConstSelectEqCircuit : Circuit :=
  mkC "addConstSelectEq"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.var 1) (.const 7)) (.const (-7))) .zero
    , .constrain (.add (.select (.var 0) (.const 7) (.var 2)) (.const (-7))) .zero ]
    [ .var 1 ]

#guard match addConstSelectEqCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.add (.select (.var 0) (.var 1) (.var 2)) (.neg _)) .zero ] => true
  | _ => false

/-- `findPartner` merges complementary non-total `.phash` checks across `.witness`/`.ledger` ops. -/
private def acrossLedgerPhashCircuit : Circuit :=
  mkC "acrossLedgerPhash"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none },
     { name := "y", var := 2, range := none },
     { name := "h", var := 3, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.mul (.var 0) (.add (.phash false [] [.var 1]) (.neg (.var 3)))) .zero
    , .witness (.var 0) "w" [.var 1] [] (.prim .field)
    , .ledger (.var 0) [] []
    , .constrain (.select (.var 0) (.const 0) (.add (.phash false [] [.var 2]) (.neg (.var 3)))) .zero ]
    [ .var 3 ]

#guard acrossLedgerPhashCircuit.guardSelect.body.size == 4
#guard acrossLedgerPhashCircuit.guardSelect.checkLedger.toBool

/-- `guardSimp` keeps `select g x 0` when `x` is a ledger read under `g`: off-circuit
    the read is 0 when `g` is 0, but the circuit leaves it free, so the select is
    what makes `r` 0. -/
private def gzReadCircuit : Circuit :=
  mkC "gzRead"
    [{ name := "g", var := 0, range := some .bool }]
    [ .constrain (.var 0) .bool
    , .ledger (.var 0) [1] []
    , .bind 2 "r" (.select (.var 0) (.var 1) (.const 0)) ]
    [ .var 2 ]

#guard match (GuardSelect.guardSimp gzReadCircuit).body.toList with
  | [ .constrain (.var 0) .bool, .ledger (.var 0) [1] [], .bind 2 "r" (.select (.var 0) (.var 1) (.const 0)) ] => true
  | _ => false

/-- `guardSimp` keeps the mask on `select c 0 1` of `eq x 0` when `x` is a guarded
    ledger read (`threading.fib`): in the circuit the read is free when `g` is 0. -/
private def gzFibCircuit : Circuit :=
  mkC "gzFib"
    [{ name := "g", var := 0, range := some .bool }]
    [ .constrain (.var 0) .bool
    , .ledger (.var 0) [1] []
    , .bind 2 "z" (.eq (.var 1) (.const 0))
    , .bind 3 "nz" (.select (.var 2) (.const 0) (.const 1))
    , .bind 4 "r" (.select (.var 0) (.var 3) (.const 0)) ]
    [ .var 4 ]

#guard match (GuardSelect.guardSimp gzFibCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .ledger (.var 0) [1] []
    , .bind 2 "z" _
    , .bind 3 "nz" _
    , .bind 4 "r" (.select (.var 0) (.var 3) (.const 0)) ] => true
  | _ => false

/-- `rwWitnessArg` inlines single-var negated-bit selects so dead bit bindings prune cleanly. -/
private def witInlineNegCircuit : Circuit :=
  mkC "witInlineNeg"
    [{ name := "b", var := 0, range := some .bool }]
    [ .constrain (.var 0) .bool
    , .bind 1 "nb" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.const 1) "w" [.var 1] [] (.prim .field) ]
    [ .var 0 ]

#guard match (GuardSelect.guardSimp witInlineNegCircuit).body.toList with
  | [ .constrain (.var 0) .bool
    , .bind 1 "nb" _
    , .witness (.const 1) "w" [.select (.var 0) (.const 0) (.const 1)] [] _ ] => true
  | _ => false

/-- Disjunctive guarded equality + product merges across intermediate bindings. -/
private def disjEqMulCircuit : Circuit :=
  mkC "disjEqMul"
    [{ name := "b", var := 0, range := some .bool },
     { name := "x", var := 1, range := none }]
    [ .constrain (.var 0) .bool
    , .constrain (.select (.var 0) (.const 0) (.add (.var 1) (.const (-3)))) .zero
    , .bind 2 "m1" (.add (.var 1) (.const (-3)))
    , .bind 3 "m2" (.add (.var 1) (.const (-1)))
    , .bind 4 "pr" (.mul (.var 2) (.var 3))
    , .bind 5 "gs" (.select (.var 0) (.var 4) (.const 0))
    , .constrain (.var 5) .zero ]
    [ .var 1 ]

#guard match disjEqMulCircuit.guardSelect.body.toList with
  | [ .constrain (.var 0) .bool
    , .constrain (.mul (.add (.var 1) (.const (-3)))
        (.select (.var 0) (.add (.var 1) (.const (-1))) (.const 1))) .zero
    , .bind 2 "m1" _
    , .bind 3 "m2" _
    , .bind 4 "pr" _
    , .bind 5 "gs" _ ] => true
  | _ => false

/-- `rwWitnessArg` uses one-step `D.lookup` so nested bit definitions still inline negated-bit selects. -/
private def witInlineNestedBitCircuit : Circuit :=
  mkC "witInlineNestedBit"
    [{ name := "x", var := 0, range := none },
     { name := "y", var := 1, range := none }]
    [ .bind 2 "b" (.select (.eq (.var 0) (.const 0)) (.eq (.var 1) (.const 0)) (.const 0))
    , .bind 3 "nb" (.select (.var 2) (.const 0) (.const 1))
    , .witness (.const 1) "w" [.var 3] [] (.prim .field) ]
    [ .var 2 ]

#guard match (GuardSelect.guardSimp witInlineNestedBitCircuit).body.toList with
  | [ .bind 2 "b" _
    , .bind 3 "nb" _
    , .witness (.const 1) "w" [.select (.var 2) (.const 0) (.const 1)] [] _ ] => true
  | _ => false

end Examples.OptGuardSelect