import Damp

/-! Ordinary circuits that `Zkir.IrSource.checkInCircuit` must accept: each is
emitted at all seven flag sets and every `Emit.circuit` call must succeed. They
aim at its bound analysis (rule (d): the operands of a `less_than` of odd or
small width must be bounded in the circuit): arithmetic and comparisons at odd
and even widths over inputs, witness results and ledger reads, `Uint.sub`,
casts, loops with accumulators, structures, `Maybe`, vectors and bytes. -/
namespace Examples.InCircuitAccept
open Damp Damp.IR

ledger
  c16 : Cell Uint16
  c5 : Cell (Uint 20)
  c100 : Cell (Uint 100)
  f : Cell Field
  cnt : Counter
  bal : Cell Uint64
  m : Map Uint8 (Uint 100)
  mb : Cell (Maybe (Uint 20))
  bs : Cell (Bytes 4)

witness w20 : Uint 20
witness w100 : Uint 100
witness w16 : Uint16
witness wf : Field

struct Pair where
  a : Uint 20
  b : Uint 100

circuit sumSub (amt secret : Uint16) : Uint16 := do
  const combined := amt + secret
  const r ← combined.sub secret
  r.castTo 65535

circuit sumCast (amt secret : Uint16) : Uint 131071 := do
  (amt + secret).castTo 131071

circuit oddLt (a b : Uint 20) : Boolean := return disclose (a <. b)

circuit oddLtSum (a b : Uint 20) : Boolean := return disclose ((a + b) <. (b + b))

circuit oddLtLit (a : Uint 100) : Boolean := return disclose (a <. 37)

circuit smallLt (a : Uint 5) (b : Uint 3) : Boolean := return disclose (a <. b)

circuit oddMul (a b : Uint 20) : Boolean := return disclose ((a * b) <. (a * a))

circuit oddSub (a b : Uint 100) : Uint 100 := do
  const d ← (disclose a).sub (disclose b)
  return d

circuit chainSub (a b c : Uint 100) : Uint 100 := do
  const d ← (disclose a).sub (disclose b)
  const e ← d.sub (disclose c)
  return e

circuit sumSubOdd (a b : Uint 100) : Uint 200 := do
  const s := disclose a + disclose b
  s.sub (disclose b)

circuit widenLt (a : Uint 20) (b : Uint 100) : Boolean := return disclose (a.widen (k := 100) <. b)

circuit castDown (a : Uint 100) : Uint 20 := (disclose a).castTo 20

circuit castLt (a : Uint 100) : Boolean := do
  const x ← (disclose a).castTo 20
  return x <. 7

circuit fieldToUint (x : Field) : Boolean := do
  const u ← (disclose x).toUint 100
  return u <. 50

circuit witOdd : Boolean := do
  const x ← w20
  return disclose (x <. 9)

circuit witSum : Boolean := do
  const x ← w20
  const y ← w100
  return disclose ((x + y) <. (y + Uint.lit 5))

circuit witSub : Uint 100 := do
  const x ← w100
  const y ← w20
  const d ← x.sub (y.widen (k := 100))
  return disclose d

circuit witMixed (a : Uint 20) : Boolean := do
  const x ← w20
  return disclose (x + a <. 30)

circuit ledgerEven : Boolean := do
  return (← c16.read) <. 100

circuit ledgerOdd : Boolean := do
  return (← c100.read) <. 50

circuit ledgerOddSum (k : Uint 20) : Boolean := do
  return (← c5.read) + disclose k <. 40

circuit counterLimit (limit : Uint64) : Boolean := do
  return (← cnt.read) + Uint.lit 1 <. disclose limit

circuit balanceSub (amount : Uint64) : Unit := do
  const b ← bal.read
  const r ← b.sub (disclose amount)
  bal.write r

circuit ledgerOddSub (amount : Uint 100) : Unit := do
  const b ← c100.read
  const r ← b.sub (disclose amount)
  c100.write r

circuit mapOdd (k : Uint8) : Boolean := do
  const v ← m.lookup (disclose k)
  return v <. 7

circuit loopAcc (v : Vector (Uint 20) 4) : Boolean := do
  let mut acc : Field := 0
  for i in [0:4] do
    acc := acc + (v[i]!).toField
  const u ← (disclose acc).toUint 100
  return u <. 50

circuit loopCmp (v : Vector (Uint 20) 3) : Boolean := do
  let mut ok := Boolean.true
  for i in [0:3] do
    ok := ok &&. v[i]! <. 10
  return disclose ok

circuit pairCmp (p : Pair) : Boolean := return disclose (p.a.widen (k := 100) <. p.b)

circuit pairSum (p : Pair) : Boolean := return disclose (p.a + p.b <. 77)

circuit maybeCmp (x : Maybe (Uint 20)) : Boolean :=
  return disclose (x.isSome &&. x.value <. 5)

circuit maybeLedger : Boolean := do
  const x ← mb.read
  return x.isSome &&. x.value <. 5

circuit selOdd (c : Boolean) (a b : Uint 20) : Boolean :=
  return disclose ((select c a b) <. 11)

circuit selSum (c : Boolean) (a b : Uint 20) : Boolean :=
  return disclose ((select c (a + b) (b.widen (k := 40))) <. 11)

circuit boolUint (c : Boolean) (a : Uint 1) : Boolean :=
  return disclose (c.toUint <. a)

circuit byteCmp (b : Bytes 4) : Boolean := do
  const u ← (disclose b).toUint 100
  return u <. 9

circuit bytesLedger : Boolean := do
  const u ← (← bs.read).toUint 100
  return u <. 9

circuit guardedSub (g : Boolean) (a b : Uint 100) : Uint 100 := do
  if% disclose g then do
    const d ← (disclose a).sub (disclose b)
    c100.write d
  c100.read

circuit guardedWit (g : Boolean) : Boolean := do
  const v ← if% disclose g then (do let x ← w20; pure (disclose x)) else pure (Uint.lit 0).widen
  return v <. 3

circuit guardedLedger (g : Boolean) : Boolean := do
  const v ← if% disclose g then c5.read else pure (Uint.lit 0).widen
  return v <. 3

circuit fieldCast (x : Field) (y : Uint 20) : Boolean := do
  const u ← (disclose x).toUint 20
  return u + disclose y <. 33

circuit mulSmall (a : Uint 5) (b : Uint 3) : Boolean := return disclose (a * b <. 9)

circuit sub17 (a b : Uint16) : Uint 131070 := do
  const s := disclose a + disclose b
  s.sub (disclose a + disclose a)

circuit nestedSel (c d : Boolean) (a b : Uint 20) : Boolean :=
  return disclose (select c ((select d a b).widen (k := 40)) (a + b) <. 100)

circuit counterOdd (k : Uint 20) : Unit := do
  const n ← cnt.read
  require (n <. 1000) "full"
  cnt.increment (disclose k).widen

circuit eqThenLt (a b : Uint 20) : Boolean := return disclose (a ==. b ||. a <. b)

circuit tripleSum (a b c : Uint 20) : Boolean := return disclose (a + b + c <. 60)

contract inCircuitAccept

/-- The seven flag sets. -/
def levels : List (OptLevel × Bool) :=
  [(.none, false), (.default, false), (.full, false), (.max, false),
   (.default, true), (.full, true), (.max, true)]

/-- Every circuit that cannot be emitted at some flag set, with the reason. -/
def refused : List String :=
  levels.flatMap fun (l, lo) =>
    contract.circuits.filterMap fun c =>
      match Emit.circuit (buildPassWith l lo c) with
      | .ok _ => none
      | .error e => some s!"{reprStr l} {lo} {c.name}: {e}"

#guard refused.isEmpty
#guard contract.circuits.length ≥ 40

end Examples.InCircuitAccept
