import P2A.CollisionPeripheral
import P2A.SampledMultiplicity

/-!
Collision additivity for a change in the unit of time. Every little-o statement
runs over all widths with the displayed depths fixed. Positivity of the scale
is an explicit hypothesis of the additivity implications.
-/

namespace P2A.CollisionPowers
open P2A.Core Filter Asymptotics
open P2A.RingTrace (collisionSeq)
open P2A.CriticalSequence (R)
open scoped Classical

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- A separate signed comparison for each fixed positive depth. -/
def AllDepths : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (fun n : ℕ => (collisionSeq f ⟨r⟩ n : ℝ) -
      (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)

/-- The reference depth is p. The comparison depth is p times k. -/
def Comparison (p k : ℕ) : Prop :=
  (fun n : ℕ => (collisionSeq f ⟨p * k⟩ n : ℝ) -
    (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)

/-- The multiplier may depend on the threshold, but is fixed over all widths. -/
def UnboundedSamples (p : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Comparison f p k

/-- Each requested depth needs only one sufficiently large sample. -/
theorem of_unbounded (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p)
    (samples : UnboundedSamples f p) : AllDepths f := by
  intro r hr
  obtain ⟨k, hrk, hk, small⟩ := samples r
  have cover : r ≤ p * k := hrk.trans (Nat.le_mul_of_pos_left k hp)
  have circle := CollisionPeripheral.sampled f hR p k hp hk small
  apply (CollisionPeripheral.real_iff f hR r 1 r hr one_pos).mpr
  intro z hz
  exact (SampledMultiplicity.peripheral f hR hp hk rfl circle z hz r hr cover).2

/-- The converse uses the comparisons at p*k and p, including k = 1. -/
theorem all_samples (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p)
    (fine : AllDepths f) : ∀ k : ℕ, 1 ≤ k → Comparison f p k := by
  intro k hk
  have hpk : 1 ≤ p * k := Nat.mul_pos hp hk
  apply (CollisionPeripheral.real_iff f hR (p * k) p k hpk hp).mpr
  intro z hz
  have top := (CollisionPeripheral.real_iff f hR (p * k) 1 (p * k) hpk one_pos).mp
    (fine (p * k) hpk) z hz
  have base := (CollisionPeripheral.real_iff f hR p 1 p hp one_pos).mp (fine p hp) z hz
  rw [top, base, Nat.mul_comm p k, Nat.mul_assoc]

/-- Pairwise equivalences of fine, full sampled and unbounded sampled comparisons. -/
theorem sampling_iff (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p) :
    (AllDepths f ↔ ∀ k : ℕ, 1 ≤ k → Comparison f p k) ∧
    ((∀ k : ℕ, 1 ≤ k → Comparison f p k) ↔ UnboundedSamples f p) ∧
    (AllDepths f ↔ UnboundedSamples f p) := by
  have full := all_samples f hR p hp
  have back := of_unbounded f hR p hp
  have cofinal : (∀ k : ℕ, 1 ≤ k → Comparison f p k) → UnboundedSamples f p := by
    intro h N
    exact ⟨N + 2, by omega, by omega, h _ (by omega)⟩
  exact ⟨⟨full, fun h => back (cofinal h)⟩,
    ⟨cofinal, fun h => full (back h)⟩, ⟨fun h => cofinal (full h), back⟩⟩

/-- Exact counts for the literal powered rule at every depth, including zero. -/
theorem collisionSeq_power (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    collisionSeq (Iterate.rule f ⟨p⟩ hp) ⟨k⟩ = collisionSeq f ⟨p * k⟩ := by
  funext n
  by_cases hn : 0 < n
  · rw [RingTrace.collisionSeq, dif_pos hn, RingTrace.collisionSeq, dif_pos hn,
      Iterate.onRing]
    simp only [Fib.collisions, Fib.size, Rule.ringAt, Function.iterate_mul]
  · simp only [RingTrace.collisionSeq, dif_neg hn]

/-- The one-step radius of the powered rule equals the original one-step radius. -/
theorem radius_power (p : ℕ) (hp : 1 ≤ p) :
    R (Iterate.rule f ⟨p⟩ hp) = R f := by
  have coarse := RingTrace.collisions_limsup (Iterate.rule f ⟨p⟩ hp) ⟨1⟩ one_pos
  rw [collisionSeq_power f p hp 1, Nat.mul_one] at coarse
  exact coarse.symm.trans ((RingTrace.collisions_limsup f ⟨p⟩ hp).trans
    (RingGrowth.rho_eq_one f ⟨p⟩ hp))

/-- Collision additivity at all fixed positive depths is invariant under powering.
The powered scale is positive, and the equivalence works in both directions. -/
theorem power_iff (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p) :
    0 < R (Iterate.rule f ⟨p⟩ hp) ∧
      (AllDepths f ↔ AllDepths (Iterate.rule f ⟨p⟩ hp)) := by
  refine ⟨(radius_power f p hp).symm ▸ hR, ?_⟩
  refine (sampling_iff f hR p hp).1.trans ?_
  simp only [AllDepths, Comparison, collisionSeq_power, radius_power, Nat.mul_one]

end P2A.CollisionPowers
