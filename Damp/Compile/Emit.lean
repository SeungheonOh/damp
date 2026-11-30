/-
Circuit IR to ZKIR v3.

Expressions are flattened to one instruction per operation, operands first and
left to right, sharing repeated subexpressions. Each ledger statement becomes
its reads as `public_input`s followed by one `impact` per VM instruction.

Typed values (`Expr.zop`, the typed statements, typed inputs and outputs) are
emitted as the ZKIR instructions of the same meaning. The native operations
of the IR have no value on a typed operand, but several of the instructions
they are emitted as do (`add` also adds curve points). Where an operand is
not certainly native (`isNative`), one instruction that fails on a typed
value is emitted first (`coerce`), so no circuit is refused for this.

The functions here are written without a state monad: each takes the emitter
state and returns the instructions it adds and the new state. That is what
`Damp/Proofs/Emit.lean` reasons about, and it is the code that runs.
-/
import Damp.IR.Basic
import Damp.IR.Disclosure
import Damp.IR.LedgerCheck
import Damp.Zkir.Checks
import Damp.Optimize.Bounds

namespace Damp.Emit
open Damp.IR Damp.Zkir

structure State where
  /-- Number of the next register. -/
  next : Nat := 0
  /-- Where each IR variable lives. -/
  vars : List (Var × Operand) := []
  /-- Expressions already computed, and where. -/
  memo : List (Expr × Operand) := []
  /-- Variables whose register the circuit constrains to 0 or 1 (`boolVars`). -/
  bools : List Var := []

/-- A result, the instructions that compute it, and the state afterwards. -/
abbrev Res (α : Type) := Except String (α × List Instr × State)

/-- Add the instruction computing `e` into a fresh register, and remember it. -/
def finish (e : Expr) (hint : String) (mk : Ident → Instr) (pre : List Instr) (s : State) :
    Operand × List Instr × State :=
  let out : Ident := ⟨hint, s.next⟩
  (.var out, pre ++ [mk out], { s with next := s.next + 1, memo := (e, .var out) :: s.memo })

/-- Whether an expression's value, when it has one, is certainly a native field
    element, given the variables that may hold a typed value. A typed
    operation certainly is when it yields only field elements, or yields one
    whenever one of its operands is one and that operand certainly is. -/
def isNative (typed : List Var) : Expr → Bool
  | .var v => !typed.contains v
  | .disclose e => isNative typed e
  | .zop .testEq _ | .zop .not _ | .zop (.reconstituteField _) _
  | .zop (.loadConstant (.wire .native) _) _ => true
  | .zop .inv [a] | .zop .neg [a] | .zop .copy [a] => isNative typed a
  | .zop .add [a, b] | .zop .mul [a, b] | .zop .condSelect [_, a, b] =>
      isNative typed a || isNative typed b
  | .zop _ _ => false
  | _ => true

/-- `e`, made to fail on a typed value unless one of `es` is certainly native:
    the typed product `e * 1`, which is `e` when `e` is native and has no value
    otherwise. -/
def checked (typed : List Var) (es : List Expr) (e : Expr) : Expr :=
  if es.any (isNative typed) then e else .zop .mul [e, .const 1]

/-- The operand and code of `checked typed es e`, from the operand `o` and code
    `pre` of `e`: one more `mul o 1` into a fresh register, unless one of `es`
    is certainly native. The ZKIR `add`, `mul`, `neg`, `test_eq`, `cond_select`
    and `constrain_eq` also take typed operands, where the native IR operation
    they are emitted for has no value; with one operand certainly native, the
    instruction fails on a typed one as the IR does. Likewise a value that no
    instruction looks at is checked where the IR asks for a field element. -/
def coerce (typed : List Var) (es : List Expr) (hint : String) (e : Expr) (o : Operand)
    (pre : List Instr) (s : State) : Operand × List Instr × State :=
  if es.any (isNative typed) then (o, pre, s)
  else finish (.zop .mul [e, .const 1]) hint (Instr.mul · o (.imm 1)) pre s

/-- The instruction computing a typed operation of the operands into a
    register, when there are as many operands as the operation takes. -/
def zopInstr : ZOp → List Operand → Option (Ident → Instr)
  | .copy, [a] => some (Instr.copy · a)
  | .loadConstant ty enc, [] => some (Instr.loadConstant ty enc ·)
  | .condSelect, [c, a, b] => some (Instr.condSelect · c a b)
  | .testEq, [a, b] => some (Instr.testEq · a b)
  | .add, [a, b] => some (Instr.add · a b)
  | .mul, [a, b] => some (Instr.mul · a b)
  | .neg, [a] => some (Instr.neg · a)
  | .inv, [a] => some (Instr.inv · a)
  | .not, [a] => some (Instr.not · a)
  | .reconstituteField bits, [d, m] => some (Instr.reconstituteField · d m bits)
  | .byteHash .persistent align, os => some (Instr.persistentHash · align os)
  | .byteHash .keccak256 align, os => some (Instr.keccak256 · align os)
  | .byteHash .sha512 align, os => some (Instr.sha512 · align os)
  | .bytesFromNatives len, os => some (Instr.bytesFromNatives · os len)
  | .toBytes, [a] => some (Instr.toBytes · a)
  | .intoBytes32, [a] => some (Instr.intoBytes32 · a)
  | .fromBytes ty, [a] => some (Instr.fromBytes ty · a)
  | .fromBytes32 ty, [a] => some (Instr.fromBytes32 ty · a)
  | .reverseBytes, [a] => some (Instr.reverseBytes · a)
  | .reverse, [a] => some (Instr.reverse · a)
  | .bytes32FromLowHigh, [lo, hi] => some (Instr.bytes32FromLowHigh · (lo, hi))
  | .slice start len, [a] => some (Instr.slice · a start len)
  | .nth idx, [a] => some (Instr.nth · a idx)
  | .concat, os => some (Instr.concat · os)
  | .boolAnd, os => some (Instr.and · os)
  | .boolOr, os => some (Instr.or · os)
  | .boolXor, os => some (Instr.xor · os)
  | .ecMul, [a, scalar] => some (Instr.ecMul · a scalar)
  | .ecMulGen, [scalar] => some (Instr.ecMulGenerator · scalar)
  | .hashToCurve, os => some (Instr.hashToCurve · os)
  | .fromCoords, [x, y] => some (Instr.fromCoordinates · (x, y))
  | .jubjubScalarFromNative, [a] => some (Instr.jubjubScalarFromNative · a)
  | _, _ => none

/-- `coerce`, on the result of compiling `e`. -/
def coerced (typed : List Var) (es : List Expr) (hint : String) (e : Expr) :
    Res Operand → Res Operand
  | .error m => .error m
  | .ok (o, pre, s) => .ok (coerce typed es hint e o pre s)

mutual
def expr (typed : List Var) (hint : String) : Expr → State → Res Operand
  | .var v, s =>
      match s.vars.lookup v with
      | some o => .ok (o, [], s)
      | none => .error s!"variable {v} used before it is bound"
  | .const c, s => .ok (.imm c, [], s)
  | .invalid msg, _ => .error msg
  | .disclose e, s => expr typed hint e s
  | e@(.add a b), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match coerced typed [a, b] "t" a (expr typed "t" a s) with
        | .error m => .error m
        | .ok (a', is1, s1) =>
          match expr typed "t" b s1 with
          | .error m => .error m
          | .ok (b', is2, s2) => .ok (finish e hint (Instr.add · a' b') (is1 ++ is2) s2)
  | e@(.mul a b), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match coerced typed [a, b] "t" a (expr typed "t" a s) with
        | .error m => .error m
        | .ok (a', is1, s1) =>
          match expr typed "t" b s1 with
          | .error m => .error m
          | .ok (b', is2, s2) => .ok (finish e hint (Instr.mul · a' b') (is1 ++ is2) s2)
  | e@(.neg a), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match coerced typed [a] "t" a (expr typed "t" a s) with
        | .error m => .error m
        | .ok (a', is1, s1) => .ok (finish e hint (Instr.neg · a') is1 s1)
  | e@(.lt bits a b), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match expr typed "t" a s with
        | .error m => .error m
        | .ok (a', is1, s1) =>
          match expr typed "t" b s1 with
          | .error m => .error m
          | .ok (b', is2, s2) => .ok (finish e hint (Instr.lessThan · a' b' bits) (is1 ++ is2) s2)
  | e@(.eq a b), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match coerced typed [a, b] "t" a (expr typed "t" a s) with
        | .error m => .error m
        | .ok (a', is1, s1) =>
          match expr typed "t" b s1 with
          | .error m => .error m
          | .ok (b', is2, s2) => .ok (finish e hint (Instr.testEq · a' b') (is1 ++ is2) s2)
  | e@(.select c a b), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match expr typed "t" c s with
        | .error m => .error m
        | .ok (c', is0, s0) =>
          match coerced typed [a, b] "t" a (expr typed "t" a s0) with
          | .error m => .error m
          | .ok (a', is1, s1) =>
            match expr typed "t" b s1 with
            | .error m => .error m
            | .ok (b', is2, s2) =>
                .ok (finish e hint (Instr.condSelect · c' a' b') (is0 ++ is1 ++ is2) s2)
  | e@(.hash xs), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match exprs typed xs s with
        | .error m => .error m
        | .ok (xs', is1, s1) => .ok (finish e hint (Instr.transientHash · xs') is1 s1)
  | e@(.phash high align xs), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match exprs typed xs s with
        | .error m => .error m
        | .ok (xs', is1, s1) =>
            -- One hash yields both halves: `bytes_into_natives` returns the low
            -- 31 bytes first, then the top byte.
            let bytes : Ident := ⟨"bytes", s1.next⟩
            let lo : Ident := ⟨"t", s1.next + 1⟩
            let hi : Ident := ⟨"t", s1.next + 2⟩
            .ok (.var (if high then hi else lo),
              is1 ++ [.persistentHash bytes align xs', .bytesIntoNatives [lo, hi] (.var bytes)],
              { s1 with next := s1.next + 3, memo :=
                  (Expr.phash true align xs, .var hi) :: (Expr.phash false align xs, .var lo) :: s1.memo })
  | e@(.divmod quot bits a), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match expr typed "t" a s with
        | .error m => .error m
        | .ok (a', is1, s1) =>
            -- One instruction yields both the quotient and the remainder.
            let q : Ident := ⟨"tmp", s1.next⟩
            let r : Ident := ⟨"tmp", s1.next + 1⟩
            .ok (.var (if quot then q else r),
              is1 ++ [.divModPowerOfTwo [q, r] a' bits],
              { s1 with next := s1.next + 2, memo :=
                  (Expr.divmod true bits a, .var q) :: (Expr.divmod false bits a, .var r) :: s1.memo })
  | e@(.zop op args), s =>
      match s.memo.lookup e with
      | some o => .ok (o, [], s)
      | none =>
        match exprs typed args s with
        | .error m => .error m
        | .ok (os, is1, s1) =>
          match zopInstr op os with
          | some mk => .ok (finish e hint mk is1 s1)
          | none => .error s!"{reprStr op} is given {os.length} operands"
def exprs (typed : List Var) : List Expr → State → Res (List Operand)
  | [], s => .ok ([], [], s)
  | x :: xs, s =>
      match expr typed "t" x s with
      | .error m => .error m
      | .ok (x', is1, s1) =>
        match exprs typed xs s1 with
        | .error m => .error m
        | .ok (xs', is2, s2) => .ok (x' :: xs', is1 ++ is2, s2)
end

/-- The instructions checking that `o` is in a range. -/
def constrain (o : Operand) (r : Range) (s : State) : List Instr × State :=
  match r with
  | .zero => ([.constrainEq o (.imm 0)], s)
  | .bool => ([.constrainToBoolean o], s)
  | .bits n => ([.constrainBits o n], s)
  | .below bound width =>
      let t : Ident := ⟨"tmp", s.next⟩
      ([.lessThan t o (.imm bound) width, .assert (.var t)], { s with next := s.next + 1 })

/-- A guard that is literally 1 is printed as "no guard" on input instructions. -/
def optGuard : Operand → Option Operand
  | .imm 1 => none
  | g => some g

/-- Give `v` a register. A variable may be bound only once: sharing of
    computed expressions relies on a variable never changing its meaning. -/
def bindVar (v : Var) (o : Operand) (s : State) : Except String State :=
  if (s.vars.lookup v).isSome then .error s!"variable {v} is bound twice"
  else .ok { s with vars := (v, o) :: s.vars }

/-- One input instruction per variable, each followed by its range check. -/
def reads (mk : IrType → Ident → Instr) : List (Var × IrType × Option Range) → State → Res Unit
  | [], s => .ok ((), [], s)
  | (v, ty, range) :: rest, s =>
      let o : Ident := ⟨"t", s.next⟩
      match bindVar v (.var o) { s with next := s.next + 1 } with
      | .error m => .error m
      | .ok s1 =>
        let (cs, s2) := match range with
          | some r => constrain (.var o) r s1
          | none => ([], s1)
        match reads mk rest s2 with
        | .error m => .error m
        | .ok ((), is, s3) => .ok ((), mk ty o :: cs ++ is, s3)

/-- Give each variable a fresh register, in order. -/
def bindFresh : List Var → State → Except String (List Ident × State)
  | [], s => .ok ([], s)
  | v :: vs, s =>
      let o : Ident := ⟨"t", s.next⟩
      match bindVar v (.var o) { s with next := s.next + 1 } with
      | .error m => .error m
      | .ok s1 =>
        match bindFresh vs s1 with
        | .error m => .error m
        | .ok (os, s2) => .ok (o :: os, s2)

/-- The instruction unpacking `o` into the registers `ids`, when there are as
    many as the instruction takes. -/
def unpackInstr : UnpackOp → Operand → List Ident → Option Instr
  | .encode, o, ids => some (.encode o ids)
  | .bytesIntoNatives, o, ids => some (.bytesIntoNatives ids o)
  | .bytes32IntoLowHigh, o, [lo, hi] => some (.bytes32IntoLowHigh (lo, hi) o)
  | .intoCoords, o, [x, y] => some (.intoCoordinates (x, y) o)
  | _, _, _ => none

/-- Unpack `o` into fresh registers, one per output variable. -/
def unpack (op : UnpackOp) (o : Operand) (outs : List Var) (s : State) : Res Unit :=
  match bindFresh outs s with
  | .error m => .error m
  | .ok (ids, s1) =>
    match unpackInstr op o ids with
    | some i => .ok ((), [i], s1)
    | none => .error s!"{reprStr op} is given {outs.length} outputs"

/-- One `public_input` per typed ledger read, each followed by the `encode` of
    the value into its encoded variables unless it is a native read that is its
    own encoding (`IR.readLedgerTyped`). -/
def ledgerReads (g : Option Operand) : List (Var × IrType × List Var) → State → Res Unit
  | [], s => .ok ((), [], s)
  | (v, ty, encVars) :: rest, s =>
      let o : Ident := ⟨"t", s.next⟩
      match bindVar v (.var o) { s with next := s.next + 1 } with
      | .error m => .error m
      | .ok s1 =>
        match (if ty == .native && encVars == [v] then .ok ((), [], s1)
          else unpack .encode (.var o) encVars s1) with
        | .error m => .error m
        | .ok ((), es, s2) =>
          match ledgerReads g rest s2 with
          | .error m => .error m
          | .ok ((), is, s3) => .ok ((), .publicInput ty o g :: es ++ is, s3)

/-- Compile expressions the IR reads as field elements where no instruction
    need look at them, in order: each is checked unless it is certainly native. -/
def nativeExprs (typed : List Var) : List Expr → State → Res (List Operand)
  | [], s => .ok ([], [], s)
  | x :: xs, s =>
      match coerced typed [x] "t" x (expr typed "t" x s) with
      | .error m => .error m
      | .ok (x', is1, s1) =>
        match nativeExprs typed xs s1 with
        | .error m => .error m
        | .ok (xs', is2, s2) => .ok (x' :: xs', is1 ++ is2, s2)

/-- Compile the operands of each on-chain instruction, in order. Every operand
    is checked unless it is certainly native: an `impact` whose guard does not
    hold does not look at its operands, where the IR still asks for field
    elements. -/
def operands (typed : List Var) : List (List Expr) → State → Res (List (List Operand))
  | [], s => .ok ([], [], s)
  | xs :: rest, s =>
      match nativeExprs typed xs s with
      | .error m => .error m
      | .ok (os, is1, s1) =>
        match operands typed rest s1 with
        | .error m => .error m
        | .ok (oss, is2, s2) => .ok (os :: oss, is1 ++ is2, s2)

/-- A check `constrain (a + k) zero` with `k` a constant, as `(a, k)`: emitted
    as one `constrain_eq a (-k)` instead of an `add` and a `constrain_eq`
    against 0, one row fewer (`zkir-v3 mock-compile`). `Circuit.assertZero`
    (`--O2`) writes `assert (a == k)` this way. -/
def zeroShift : Expr → Range → Option (Expr × Int)
  | .add a (.const k), .zero => some (a, k)
  | _, _ => none

/-- A check `constrain (a + -b) zero`, as `(a, b)`: emitted as one
    `constrain_eq a b` instead of `neg`, `add`, and `constrain_eq` against 0,
    two instructions and two rows fewer. `Circuit.assertZero` (`--O2`) writes
    `assert (a == b)` this way. -/
def zeroDiff : Expr → Range → Option (Expr × Expr)
  | .add a (.neg b), .zero => some (a, b)
  | _, _ => none

/-- The immediate `-k`, as the canonical field element. -/
def negImm (k : Int) : Operand := .imm ((-(Fr.ofInt k)).val : Int)

/-- A witness call: the guard, then one `private_input` per result, each
    followed by its range check. With nothing to read no instruction looks at
    the guard, so it is checked unless it is certainly native. -/
def witnessCall (typed : List Var) (guard : Expr) (outs : List (Var × IrType × Option Range))
    (s : State) : Res Unit :=
  match (if outs.isEmpty then coerced typed [guard] "t" guard (expr typed "t" guard s)
    else expr typed "t" guard s) with
  | .error m => .error m
  | .ok (g, is, s1) =>
    match reads (fun ty o => .privateInput ty o (optGuard g)) outs s1 with
    | .error m => .error m
    | .ok ((), rs, s2) => .ok ((), is ++ rs, s2)

/-- A ledger statement: the guard, its reads, the operands of every
    instruction, then one `impact` per instruction. With nothing to read or run
    no instruction looks at the guard, so it is checked unless it is certainly
    native. -/
def ledgerCall (typed : List Var) (guard : Expr) (rds : List (Var × IrType × List Var))
    (ops : List (Impact.Op Expr)) (s : State) : Res Unit :=
  match (if rds.isEmpty && ops.isEmpty then coerced typed [guard] "t" guard (expr typed "t" guard s)
    else expr typed "t" guard s) with
  | .error m => .error m
  | .ok (g, is, s1) =>
    match ledgerReads (optGuard g) rds s1 with
    | .error m => .error m
    | .ok ((), rs, s2) =>
      -- Operands of every instruction are computed before the first `impact`.
      match operands typed (ops.map fun op => op.encode Expr.const) s2 with
      | .error m => .error m
      | .ok (oss, os, s3) => .ok ((), is ++ rs ++ os ++ oss.map (Instr.impact g), s3)

/-- A native witness result, as a typed one. -/
def typedOut (o : Var × Option Range) : Var × IrType × Option Range := (o.1, .native, o.2)

/-- A native ledger read, as a typed one that is its own encoding. -/
def typedRead (v : Var) : Var × IrType × List Var := (v, .native, [v])

/-- Whether the register an expression is emitted to holds 0 or 1 in every
    assignment that satisfies the synthesized circuit, given the variables `bs`
    whose registers do (`boolVars`). The circuit's `test_eq`, `less_than`, `not`
    and `and`/`or`/`xor` produce a bit, a `cond_select` between two such values
    is one, and so are the constants 0 and 1; any other operation, and a
    native `private_input` or `public_input`, may hold any field element. -/
def inCircuitBool (bs : List Var) : Expr → Bool
  | .var v => bs.contains v
  | .const k => k == 0 || k == 1
  | .disclose e => inCircuitBool bs e
  | .eq .. | .lt .. => true
  | .select _ a b => inCircuitBool bs a && inCircuitBool bs b
  | .zop .testEq _ | .zop .not _ | .zop .boolAnd _ | .zop .boolOr _ | .zop .boolXor _ => true
  | .zop .condSelect [_, a, b] => inCircuitBool bs a && inCircuitBool bs b
  | _ => false

/-- The instruction requiring `o` to be 1. The IR's `assert` means "the
    condition is 1", and so does the ZKIR `assert` when it is checked off-circuit
    (`Zkir.Instr.step`); the synthesized circuit enforces only "the operand is
    not 0" (`assert_non_zero`). That is the same when the operand is
    constrained to 0 or 1 elsewhere in the circuit (`bit`); otherwise the
    equality `constrain_eq o 1` is emitted, which means "o = 1" both off-circuit
    and in the circuit. `Zkir.IrSource.checkInCircuit` checks the result. -/
def assertOne (bit : Bool) (o : Operand) : Instr :=
  if bit then .assert o else .constrainEq o (.imm 1)

/-- A range check that only 0 and 1 pass. -/
def bitRange : Range → Bool
  | .zero | .bool => true
  | .bits n => n ≤ 1
  | .below .. => false

/-- The variable an expression is, under `disclose`s. -/
def exprVar : Expr → Option Var
  | .var v => some v
  | .disclose e => exprVar e
  | _ => none

/-- Variables whose register every assignment satisfying the emitted circuit
    sets to 0 or 1: Boolean inputs, a variable range-checked to 0 or 1 by a
    `constrain` or by its witness call (the check is emitted unguarded), a
    Boolean witness result or ledger read (the circuit assigns a typed Boolean
    input as one bit), and a binding of an expression that is 0 or 1 by
    `inCircuitBool`. A constraint holds of the whole assignment, so a check
    anywhere in the body counts. -/
def boolVars (c : Circuit) : List Var :=
  let bitTy (ty : IrType) : Bool := ty == .wire .bool
  let base := c.inputs.filterMap (fun i => if bitTy i.ty then some i.var else none) ++
    c.body.toList.flatMap fun
      | .constrain e r => if bitRange r then (exprVar e).toList else []
      | .witness _ _ _ outs _ =>
          outs.filterMap fun (v, r) => if r.any bitRange then some v else none
      | .witnessTyped _ _ _ outs _ =>
          outs.filterMap fun (v, ty, r) => if bitTy ty || r.any bitRange then some v else none
      | .ledgerTyped _ rds _ =>
          rds.filterMap fun (v, ty, _) => if bitTy ty then some v else none
      | _ => []
  c.body.foldl (fun bs st => match st with
      | .bind v _ e | .bindVal v _ e => if inCircuitBool bs e then v :: bs else bs
      | _ => bs) base

/-- `typed` lists the variables that may hold a typed value (`Circuit.typedVars`). -/
def stmt (typed : List Var) : Stmt → State → Res Unit
  | .bind v hint e, s =>
      match coerced typed [e] hint e (expr typed hint e s) with
      | .error m => .error m
      | .ok (o, is, s1) =>
        match bindVar v o s1 with
        | .error m => .error m
        | .ok s2 => .ok ((), is, s2)
  | .assert cond _, s =>
      match expr typed "t" cond s with
      | .error m => .error m
      | .ok (o, is, s1) => .ok ((), is ++ [assertOne (inCircuitBool s.bools cond) o], s1)
  | .constrain e r, s =>
      match zeroShift e r with
      | some (a, k) =>
          match expr typed "t" a s with
          | .error m => .error m
          | .ok (o, is, s1) => .ok ((), is ++ [.constrainEq o (negImm k)], s1)
      | none =>
      match zeroDiff e r with
      | some (a, b) =>
          match coerced typed [a, b] "t" a (expr typed "t" a s) with
          | .error m => .error m
          | .ok (oa, is1, s1) =>
            match expr typed "t" b s1 with
            | .error m => .error m
            | .ok (ob, is2, s2) => .ok ((), is1 ++ is2 ++ [.constrainEq oa ob], s2)
      | none =>
      match expr typed "t" e s with
      | .error m => .error m
      | .ok (o, is, s1) =>
        let (cs, s2) := constrain o r s1
        .ok ((), is ++ cs, s2)
  | .witness guard _ _ outs _, s =>
      witnessCall typed guard (outs.map typedOut) s
  | .ledger guard rds ops, s =>
      ledgerCall typed guard (rds.map typedRead) ops s
  | .bindVal v hint e, s =>
      match expr typed hint e s with
      | .error m => .error m
      | .ok (o, is, s1) =>
        match bindVar v o s1 with
        | .error m => .error m
        | .ok s2 => .ok ((), is, s2)
  | .constrainEq a b, s =>
      match expr typed "t" a s with
      | .error m => .error m
      | .ok (oa, is1, s1) =>
        match expr typed "t" b s1 with
        | .error m => .error m
        | .ok (ob, is2, s2) => .ok ((), is1 ++ is2 ++ [.constrainEq oa ob], s2)
  | .unpack op input outs, s =>
      match expr typed "t" input s with
      | .error m => .error m
      | .ok (o, is, s1) =>
        match unpack op o outs s1 with
        | .error m => .error m
        | .ok ((), us, s2) => .ok ((), is ++ us, s2)
  | .witnessTyped guard _ _ outs _, s => witnessCall typed guard outs s
  | .ledgerTyped guard rds ops, s => ledgerCall typed guard rds ops s

def stmts (typed : List Var) : List Stmt → State → Res Unit
  | [], s => .ok ((), [], s)
  | st :: rest, s =>
      match stmt typed st s with
      | .error m => .error m
      | .ok ((), is1, s1) =>
        match stmts typed rest s1 with
        | .error m => .error m
        | .ok ((), is2, s2) => .ok ((), is1 ++ is2, s2)

/-- Give each circuit input a register. -/
def inputs : List Input → State → Except String (List (Ident × IrType) × State)
  | [], s => .ok ([], s)
  | i :: rest, s =>
      let n : Ident := ⟨i.name, s.next⟩
      match bindVar i.var (.var n) { s with next := s.next + 1 } with
      | .error m => .error m
      | .ok s1 =>
        match inputs rest s1 with
        | .error m => .error m
        | .ok (ins, s2) => .ok ((n, i.ty) :: ins, s2)

/-- Emit a circuit exactly as given. -/
def circuitCore (c : Circuit) : Except String IrSource :=
  match inputs c.inputs {} with
  | .error m => .error m
  | .ok (ins, s0) =>
    match stmts c.typedVars c.body.toList { s0 with bools := boolVars c } with
    | .error m => .error m
    | .ok ((), body, s1) =>
      match exprs c.typedVars (c.outputs.map Prod.fst) s1 with
      | .error m => .error m
      | .ok (outs, tail, _) =>
          .ok { inputs := ins, outputs := c.outputs.map Prod.snd, commCommitment := c.commCommitment,
                instructions := (body ++ tail ++ if outs.isEmpty then [] else [Instr.output outs]).toArray }

/-- Variables a statement reads. -/
def uses : Stmt → List Var
  | .bind _ _ e => e.vars
  | .assert c _ => c.vars
  | .constrain e _ => e.vars
  | .witness g _ args _ _ => g.vars ++ Expr.varsList args
  | .ledger g _ ops | .ledgerTyped g _ ops =>
      g.vars ++ ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars
  | .bindVal _ _ e => e.vars
  | .constrainEq a b => a.vars ++ b.vars
  | .unpack _ input _ => input.vars
  | .witnessTyped g _ args _ _ => g.vars ++ Expr.varsList args

/-- Each statement with the facts known when control reaches it: the upper
    bounds `Bounds.stmt` establishes from the statements before it (range
    checks, witness result ranges, bounds of bindings, asserted comparisons). -/
def annotate (f : IR.Bounds.UB) : List Stmt → List (Stmt × IR.Bounds.UB)
  | [] => []
  | s :: rest => (s, f) :: annotate (IR.Bounds.stmt f s).2 rest

/-- The variable a guard or condition is, if it is one. -/
def varOf : Expr → List Var
  | .var u => [u]
  | _ => []

mutual
/-- Variables whose value must be 0 or 1 for the expression to have one: the
    conditions of its `select`s that are variables. -/
def needsBool : Expr → List Var
  | .select c a b => varOf c ++ needsBool c ++ needsBool a ++ needsBool b
  | .add a b | .mul a b | .eq a b | .lt _ a b => needsBool a ++ needsBool b
  | .neg a | .disclose a | .divmod _ _ a => needsBool a
  | .hash xs | .phash _ _ xs => needsBoolList xs
  | .var _ | .const _ | .invalid _ | .zop .. => []
def needsBoolList : List Expr → List Var
  | [] => []
  | x :: xs => needsBool x ++ needsBoolList xs
end

/-- Variables whose value must be 0 or 1 for the statement to run: those of its
    native expressions, an asserted variable, and the guard of a witness call
    or ledger statement that reads or runs something. -/
def stmtNeedsBool : Stmt → List Var
  | .bind _ _ e => needsBool e
  | .assert c _ => varOf c ++ needsBool c
  | .constrain e _ => needsBool e
  | .witness g _ _ outs _ => (if outs.isEmpty then [] else varOf g) ++ needsBool g
  | .ledger g reads ops => (if reads.isEmpty && ops.isEmpty then [] else varOf g) ++ needsBool g
  | .witnessTyped g _ _ outs _ => (if outs.isEmpty then [] else varOf g) ++ needsBool g
  | .ledgerTyped g reads ops => (if reads.isEmpty && ops.isEmpty then [] else varOf g) ++ needsBool g
  | .bindVal .. | .constrainEq .. | .unpack .. => []

/-- Variables a statement may change. -/
def defs : Stmt → List Var
  | .bind v _ _ => [v]
  | .witness _ _ _ outs _ => outs.map (·.1)
  | .ledger _ reads _ => reads
  | .bindVal v _ _ => [v]
  | .unpack _ _ outs => outs
  | .witnessTyped _ _ _ outs _ => outs.map (·.1)
  | .ledgerTyped _ reads _ => ledgerTypedBoundVars reads
  | .assert .. | .constrain .. | .constrainEq .. => []

/-- The state of the backward pass at a point: the statements kept from here
    on, the variables they (and the outputs) read, and variables every run of
    the kept statements that succeeds finds 0 or 1 here. -/
structure Acc where
  kept : List Stmt
  live : List Var
  bools : List Var

/-- Keep a statement. -/
def Acc.keep (s : Stmt) (acc : Acc) : Acc :=
  { kept := s :: acc.kept, live := uses s ++ acc.live,
    bools := stmtNeedsBool s ++ acc.bools.filter fun u => !(defs s).contains u }

/-- One step of the backward pass: keep a statement unless it is a `bind` of a
    variable that nothing later reads and whose expression certainly has a
    value: `Bounds.totalB` with the facts known when control reaches it, and
    with the variables that the statements after it need to be 0 or 1 taken
    as 0 or 1 (if one is not, the pruned circuit fails later anyway). -/
def pruneStep (s : Stmt × IR.Bounds.UB) (acc : Acc) : Acc :=
  match s.1 with
  | .bind v _ e =>
      if acc.live.contains v || !IR.Bounds.totalB (acc.bools.map (·, 1) ++ s.2) e then acc.keep s.1
      else acc
  | _ => acc.keep s.1

/-- The backward pass over a list of statements, given what is read afterwards. -/
def pruneList (ss : List (Stmt × IR.Bounds.UB)) (out : List Var) : Acc :=
  ss.foldr pruneStep { kept := [], live := out, bools := [] }

/-- Drop `bind`s whose variable nothing later reads, so that guards which were
    named but never needed stay out of the circuit. A binding whose expression
    might fail is kept even when unused: `Circuit.run` (and the executor)
    evaluate every binding, so dropping it would make the ZKIR accept what the
    circuit rejects. With this, the pruned circuit means exactly the circuit
    (`Emit.pruned_run_eq`, `Damp/Proofs/Shipped.lean`). -/
def pruneDeadBinds (c : Circuit) : Array Stmt :=
  (pruneList (annotate (IR.Bounds.init c.inputs []) c.body.toList)
    (c.outputs.flatMap (·.1.vars))).kept.toArray

/-- The circuit that is emitted: `c` without its unused bindings that cannot fail. -/
def pruned (c : Circuit) : Circuit := { c with body := pruneDeadBinds c }

def circuit (c : Circuit) : Except String IrSource := do
  if let e :: _ := c.errors then throw e
  let src ← circuitCore (pruned c)
  -- The obligations upstream's soundness result places on the producer.
  src.checkProducer
  return src

/-- A one-paragraph description of the emitted circuit. -/
def summary (c : Circuit) : String :=
  match circuit c with
  | .error e => s!"{c.name}: cannot be compiled: {e}"
  | .ok src =>
      let count (p : Instr → Bool) := (src.instructions.filter p).size
      let priv := count fun | .privateInput .. => true | _ => false
      let pub := count fun | .publicInput .. => true | _ => false
      let impacts := count fun | .impact .. => true | _ => false
      let asserts := count fun | .assert _ => true | _ => false
      let hashes := count fun | .transientHash .. | .persistentHash .. => true | _ => false
      s!"{c.name}: {src.instructions.size} instructions, {src.inputs.length} inputs, " ++
      s!"{src.outputs.length} outputs\n  {priv} private inputs, {pub} ledger reads, " ++
      s!"{impacts} ledger instructions, {asserts} asserts, {hashes} hashes"

/-- Why this circuit cannot be emitted, if it cannot. -/
def problem (c : Circuit) : Option String :=
  match (do let src ← circuit c; c.checkDisclosure; pure src) with
  | .ok _ => none
  | .error e => some e

end Damp.Emit
