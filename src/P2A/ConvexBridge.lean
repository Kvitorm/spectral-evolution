import P2A.TopTransport
import P2A.StackDivisibility

/-! Consecutive divisibility and convexity for the literal inverse scans. -/

namespace P2A.ConvexBridge
open P2A.Core P2A.LayerTrace
open P2A.StackDivisibility (TopIdentification depthMultiplicity)

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- At depth j, first disagreement in the top row has merger rank j. -/
theorem topIdentification : TopIdentification f := by
  intro j hj
  unfold StackDivisibility.topFactor
  refine Eq.trans ?_ (TopTransport.top_factor f ⟨j⟩ hj)
  -- The two modules choose equality on the top vertices independently.
  -- Keep both finite enumerations attached to the same graph.
  let via {V E : Type u} {v : Fintype V} {e : Fintype E}
      (G : @Graph V E v e) (d : DecidableEq V) :=
    @IntegerFactor.factor V v d (@Graph.adj V E v e G d)
  exact congrArg (via (TopRestriction.graph f ⟨j⟩ hj)) (Subsingleton.elim _ _)

/-- The literal layer factors divide their successors in ℤ[X]. -/
theorem H_dvd (j : ℕ) (hj : 0 < j) :
    H f j ∣ H f (j+1) :=
  StackDivisibility.H_dvd f (topIdentification f) j hj

/-- The square divides the product of the neighbors, with P₀ = 1. -/
theorem P_sq_dvd (j : ℕ) (hj : 0 < j) :
    P f j ^ 2 ∣ P f (j-1) * P f (j+1) :=
  StackDivisibility.P_sq_dvd f (topIdentification f) j hj

/-- Discrete convexity at each fixed nonzero complex point, including
depths at which the point has multiplicity zero. -/
theorem multiplicity_convex (j : ℕ) (hj : 0 < j) (z : ℂ) (hz : z ≠ 0) :
    2 * depthMultiplicity f j z ≤
      depthMultiplicity f (j-1) z + depthMultiplicity f (j+1) z :=
  StackDivisibility.multiplicity_convex f (topIdentification f) j hj z hz

end P2A.ConvexBridge
