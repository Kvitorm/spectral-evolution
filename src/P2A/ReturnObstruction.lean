import P2A.SampleReview
import P2A.OrbitAssembly

open P2A.Core
open P2A.CriticalSequence (R)
open P2A.CriticalImage (outputs)
open P2A.OrbitCancellation (forward)
open P2A.AvoidanceUpper (Avoid)
open P2A.JointTransfer (ringFamily jError)
open P2A.SampleReview (Both)

universe u

namespace P2A.ReturnObstruction

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  {X : Set (Line A)} {a T p k : ℕ}

/-- A return of a whole output shift at time a obstructs avoidance
starting at the next horizon. -/
theorem fails_avoid (pos : 0 < R f) (hx : X ∈ outputs f) (ha : 0 < a)
    (hit : forward f a X ∈ outputs f) (lt : a < T) : ¬ Avoid f T :=
  fun avoid => (OrbitAssembly.avoid_iff f T pos).1.mp avoid a ha lt X hx hit

/-- Beyond the return, the two comparisons cannot hold together. -/
theorem fails_both (pos : 0 < R f) (hx : X ∈ outputs f) (ha : 0 < a)
    (hit : forward f a X ∈ outputs f)
    (hp : 1 ≤ p) (hk : 2 ≤ k) (lt : a < p*k) : ¬ Both f p k := by
  intro h
  have joint := JointAssembly.sampled_joint f pos hp hk rfl (SampleReview.as_samples f h)
  have e := JointAssembly.joint f pos (ha.trans lt)
  exact fails_avoid f pos hx ha hit lt (e.2.1.mp (e.1.mp joint))

/-- The sign is for J at horizon T minus T times its one-step value.
The rate coefficient, modulus and threshold can all depend on T. -/
theorem signed (pos : 0 < R f) (hx : X ∈ outputs f) (ha : 0 < a)
    (hit : forward f a X ∈ outputs f) (lt : a < T) :
    ∃ c : ℝ, ∃ d N : ℕ, 0 < c ∧ 0 < d ∧ ∀ n : ℕ, N ≤ n → d ∣ n →
      c * R f ^ n ≤ jError (ringFamily f) f.capacity T n :=
  JointAssembly.signed_lower f (fails_avoid f pos hx ha hit lt)

/-- The comparison sets may differ. The conclusion even allows
indices zero and one in each set. -/
theorem bounded (pos : 0 < R f) (hx : X ∈ outputs f) (ha : 0 < a)
    (hit : forward f a X ∈ outputs f) (hp : 1 ≤ p) :
    BddAbove {k : ℕ | CollisionPowers.Comparison f p k} ∨
    BddAbove {k : ℕ | DeficitPowers.Comparison f p k} := by
  by_contra bad
  have cofinal (S : Set ℕ) (unb : ¬ BddAbove S) (N : ℕ) :
      ∃ k ∈ S, N ≤ k ∧ 2 ≤ k ∧ k ∈ S := by
    by_contra none
    apply unb
    refine ⟨max N 2, ?_⟩
    intro k hk
    exact le_of_not_gt fun gt => none ⟨k,hk,(le_max_left _ _).trans gt.le,
      (le_max_right _ _).trans gt.le,hk⟩
  have pair := (SampleReview.separate f pos hp
    {k | CollisionPowers.Comparison f p k} {k | DeficitPowers.Comparison f p k}
    (cofinal _ (fun h => bad (Or.inl h))) (cofinal _ (fun h => bad (Or.inr h)))).2
  have big : a < p * (a+1) := lt_of_lt_of_le (Nat.lt_succ_self a)
    (Nat.le_mul_of_pos_left (a+1) hp)
  exact fails_both f pos hx ha hit hp (show 2 ≤ a+1 by omega) big
    (pair (a+1) (Nat.succ_pos a))

end P2A.ReturnObstruction
