import Damp
import DampBlaster

/-!
# `BankBuggy`: live bug-finding on a flawed circuit

Here `transfer` reads both `fromAcc` and `toAcc` before writing either back.
Blaster both proves the exploit (`self_transfer_inflates`) and refutes
self-transfer conservation live right below the circuit.
-/

namespace BlasterExamples.BankBuggy
open Damp DampBlaster

ledger
  admin : Cell (Bytes 32)
  paused : Cell Boolean
  totalSupply : Cell Uint64
  balances : Map Uint16 Uint64

witness callerKey : Bytes 32

circuit transfer (fromAcc : Uint16) (toAcc : Uint16) (amt : Uint32) : Unit := do
  require (!.(← paused.read)) "paused"
  let fromD := disclose fromAcc
  let toD := disclose toAcc
  require (← balances.member fromD) "unknown sender"
  const fromBal ← balances.lookup fromD
  let toHas ← balances.member toD
  const toBal ← if% toHas then balances.lookup toD else pure (0 : Uint64)
  const newFrom ← fromBal.sub (amt.widen : Uint64)
  const newTo ← (toBal + (amt.widen : Uint64)).castTo 18446744073709551615
  balances.insert fromD (disclose newFrom)
  balances.insert toD (disclose newTo)

/-- Bug witness: a self-transfer (`fromAcc = toAcc`) succeeds when unpaused and funded,
    and **inflates** `balances[acc]` by `amt` while leaving `totalSupply` unchanged. -/
theorem self_transfer_inflates (acc amt : Nat) :
    (call% transfer [acc, acc, amt]).succeedsWith
      (fun w =>
        acc < U16 ∧
        0 < amt ∧ amt < U32 ∧
        paused.before w = 0 ∧
        balances.hasBefore w acc = true ∧
        amt ≤ balances.before w acc ∧
        balances.before w acc < U64 ∧
        balances.before w acc + amt < U64 ∧
        pub w 0 = 0 ∧
        pub w 1 = 1 ∧
        pub w 2 = balances.before w acc ∧
        pub w 3 = 1 ∧
        pub w 4 = balances.before w acc)
      (fun w l _ =>
        balances.after l w acc = balances.before w acc + amt ∧
        totalSupply.unchanged l w) := by
  blaster

/- Live counterexample check: Blaster refutes self-transfer conservation!
    Change `(solve-result: 1)` to `0` to see the concrete `❌ Falsified`
    counterexample directly in your editor. -/
#blaster (solve-result: 1) [∀ fromAcc toAcc amt,
  (call% transfer [fromAcc, toAcc, amt]).ensures fun w l _ =>
    fromAcc = toAcc → balances.after l w fromAcc = balances.before w fromAcc]

end BlasterExamples.BankBuggy
