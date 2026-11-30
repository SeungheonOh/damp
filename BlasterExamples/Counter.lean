import DampBlaster
import Examples.Counter

/-!
# `Counter`: live verification of `Examples.Counter.bump` + `#zkir_file` example

Verifies `Examples.Counter.bump` directly via `run%`, and also demonstrates
verifying an external `.zkir` file (`test/golden/counter/bump.zkir`) via `#zkir_file`.
-/

namespace BlasterExamples.Counter
open Damp DampBlaster Examples.Counter

/-- `count` never decreases across `bump`. -/
theorem bump_monotonic (x go stop : Nat) :
    (call% bump [x, go, stop]).ensures fun w l _ =>
      count.before w ≤ count.after l w := by
  blaster

/-- When `go = 1` and `x > 0`, `bump` strictly increases `count`. -/
theorem bump_strictly_increases_when_go_pos (x go stop : Nat) :
    (call% bump [x, go, stop]).ensuresWhen (fun _ => go = 1 ∧ 0 < x) fun w l _ =>
      count.before w < count.after l w := by
  blaster

/-- `count` increases by less than 500 per `bump` call. -/
theorem bump_bounded_step (x go stop : Nat) :
    (call% bump [x, go, stop]).ensures fun w l _ =>
      count.after l w < count.before w + 500 := by
  blaster

/-- When `go = 0`, `bump` leaves `count` and `total` unchanged and returns `count`. -/
theorem bump_noop_when_not_go (x stop : Nat) :
    (call% bump [x, 0, stop]).ensures fun w l outs =>
      count.unchanged l w ∧ total.unchanged l w ∧ outs = [count.before w] := by
  blaster

/-- When `stop = 1`, `total` is unchanged. -/
theorem bump_total_unchanged_when_stop (x go : Nat) :
    (call% bump [x, go, 1]).ensures fun w l _ =>
      total.unchanged l w := by
  blaster

/-- `cap` is immutable under `bump`. -/
theorem bump_cap_immutable (x go stop : Nat) :
    (call% bump [x, go, stop]).ensures fun w l _ =>
      cap.unchanged l w := by
  blaster

/- Non-vacuity: `bump` can succeed (falsifying `alwaysFails` exhibits a successful run). -/
#blaster (solve-result: 1) [∀ x go stop, (call% bump [x, go, stop]).alwaysFails]

/-! External `.zkir` files (e.g., emitted by `compactc`) also work directly via `#zkir_file`. -/

#zkir_file BumpGolden "test/golden/counter/bump.zkir"

theorem bump_golden_monotonic (x go stop : Nat) (world : Query → Nat) :
    World.WF world →
    (execute [.cell 1, .cell 1, .cell 1] BumpGolden [x, go, stop] world).onSuccess (fun l _ =>
      World.cell world 0 ≤ l.cell world 0) := by
  blaster

end BlasterExamples.Counter
