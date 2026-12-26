import P2A.StackLevelCount
import P2A.RingGrowth

/-!
# Radius of a nonempty interval of first differences

Offsets start at zero. All graph radii use outgoing adjacency with
parallel edges counted. No equality requires a positive radius.
-/

namespace P2A.IntervalRadius

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open scoped Matrix.Norms.Operator P2A.TopTransport

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

local notation "R" => rho (Iterate.Q f ⟨1⟩ (by decide))

theorem stack_one (t : Depth) (ht : 0 < t.val) :
    rho (machine f t).pairGraph = R :=
  (StackLevelCount.ambient_radius f t ht).symm.trans (RingGrowth.rho_eq_one f t ht)

variable (t r : Depth) (i : ℕ) (h : i + r.val ≤ t.val)
  [DecidableEq ↥(kept f t r i h)]

local notation "J" => restricted f t r i h

/-- The lift identifies the restricted radius with the shorter stack radius. -/
theorem short (_hr : 0 < r.val) :
    rho J = rho (machine f r).pairGraph :=
  CriticalLift.ambient (IntervalLift.lift f t r i h)

/-- Compare the restriction directly with the depth-one literal graph. -/
theorem one (hr : 0 < r.val) : rho J = R :=
  (short f t r i h hr).trans (stack_one f r hr)

/-- Ambient-to-restricted orientation for downstream transport. -/
theorem ambient_eq (hr : 0 < r.val) :
    rho (machine f t).pairGraph = rho J :=
  (stack_one f t (by omega)).trans (one f t r i h hr).symm

theorem positive (hr : 0 < r.val) (hp : 0 < R) :
    0 < rho J ∧ 0 < rho (machine f r).pairGraph ∧ 0 < rho (machine f t).pairGraph := by
  have p := hp.trans_eq (one f t r i h hr).symm
  exact ⟨p, p.trans_eq (short f t r i h hr), p.trans_eq (ambient_eq f t r i h hr).symm⟩

end P2A.IntervalRadius
