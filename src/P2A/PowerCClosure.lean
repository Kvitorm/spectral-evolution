import P2A.CollisionPeripheral
import P2A.PeripheralRemainder

/-!
Signed collision errors through a fixed horizon. All limits use every width.
The constants in the positive-width estimate work for the entire depth interval.
-/

namespace P2A.PowerCClosure
open P2A.Core Filter Asymptotics
open P2A.RingTrace (collisionSeq)
open P2A.CriticalSequence (R c)
open P2A.StackDivisibility (depthMultiplicity)
open P2A.LayerMultiplicity (m)
open P2A.ComponentSum (AtLevel)
open P2A.CriticalLift (Critical)
open scoped Classical Topology

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
variable {p k T : ℕ}

/-- The single sampled comparison gives one rate and one constant at all
positive widths, including for the intermediate depths. -/
theorem powerC (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧ ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (∀ n : ℕ, 0 < n →
        ‖(collisionSeq f ⟨r⟩ n : ℝ) - (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)‖ ≤ K * θ ^ n) ∧
      (fun n : ℕ => (collisionSeq f ⟨r⟩ n : ℝ) - (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =O[atTop]
        (fun n : ℕ => θ ^ n) := by
  subst T
  exact PeripheralRemainder.collision_bound f hR hp hk rfl
    (CollisionPeripheral.sampled f hR p k hp hk small)

/-- All peripheral phases are included. The horizon restricts the layer
index, while the ambient graph can have any compatible positive depth. -/
theorem peripheral_data (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)) :
    (∀ z : ℂ, ‖z‖ = R f → ∀ r : ℕ, 1 ≤ r → r ≤ T →
      m f r z = m f 1 z ∧ depthMultiplicity f r z = r * depthMultiplicity f 1 z) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ T → c f j = c f 1) ∧
    (∀ (t : Depth) (ht : 0 < t.val) (j : Layer t), j.val ≤ T →
      Fintype.card {S : Set (Pair (f.Boundary t)) //
        Critical (Iterate.Q f t ht) S ∧
        AtLevel (fun q => (Merger.layer f t q).val) j.val S} = c f 1) := by
  subst T
  have eq := CollisionPeripheral.sampled f hR p k hp hk small
  exact ⟨SampledMultiplicity.peripheral f hR hp hk rfl eq,
    SampledMultiplicity.critical_counts f hR hp hk rfl eq,
    SampledMultiplicity.literal_count f hR hp hk rfl eq⟩

/-- A smaller positive exponential is negligible on the original scale. -/
theorem smaller_isLittleO {g : ℕ → ℝ} {θ ρ : ℝ} (hρ : 0 < ρ)
    (hθ : 0 < θ) (lt : θ < ρ) (bound : g =O[atTop] (fun n : ℕ => θ ^ n)) :
    g =o[atTop] (fun n : ℕ => ρ ^ n) := by
  apply bound.trans_isLittleO
  rw [isLittleO_iff_tendsto (fun n hn => ((pow_pos hρ n).ne' hn).elim)]
  simp only [← div_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ.le hρ.le) ((div_lt_one hρ).mpr lt)

/-- Cancellation of the linear terms only needs the product identity. -/
theorem sample_of_fine (hT : T = p * k)
    (base : (fun n : ℕ => (collisionSeq f ⟨p⟩ n : ℝ) - (p : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n))
    (top : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (T : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) := by
  have idn : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =
      (fun n : ℕ => ((collisionSeq f ⟨T⟩ n : ℝ) - (T : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) -
        (k : ℝ) * ((collisionSeq f ⟨p⟩ n : ℝ) - (p : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ))) := by
    funext n
    rw [hT, Nat.cast_mul]
    ring
  rw [idn]
  exact top.sub (base.const_mul_left (k : ℝ))

/-- In the converse even separate smaller rates at p and T suffice. -/
theorem sample_iff_smaller (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) ↔
      (∃ θ : ℝ, 0 < θ ∧ θ < R f ∧
        (fun n : ℕ => (collisionSeq f ⟨p⟩ n : ℝ) - (p : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =O[atTop]
          (fun n : ℕ => θ ^ n)) ∧
      (∃ θ : ℝ, 0 < θ ∧ θ < R f ∧
        (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (T : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =O[atTop]
          (fun n : ℕ => θ ^ n)) := by
  constructor
  · intro small
    obtain ⟨θ, _, hθ, hlt, _, b⟩ := powerC f hR hp hk hT small
    have le : p ≤ T := by
      rw [hT]
      exact Nat.le_mul_of_pos_right p (by omega)
    exact ⟨⟨θ, hθ, hlt, (b p hp le).2⟩, ⟨θ, hθ, hlt, (b T (hp.trans le) le_rfl).2⟩⟩
  · rintro ⟨⟨a, ha, la, ea⟩, ⟨b, hb, lb, eb⟩⟩
    exact sample_of_fine f hT (smaller_isLittleO hR ha la ea) (smaller_isLittleO hR hb lb eb)

/-- Exactly the fine comparisons through T, for a fixed choice of p and k. -/
theorem sample_iff_through (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) ↔
    ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (fun n : ℕ => (collisionSeq f ⟨r⟩ n : ℝ) - (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) := by
  constructor
  · intro small r hr ht
    obtain ⟨θ, _, hθ, lt, _, b⟩ := powerC f hR hp hk hT small
    exact smaller_isLittleO hR hθ lt (b r hr ht).2
  · intro fine
    have le : p ≤ T := by
      rw [hT]
      exact Nat.le_mul_of_pos_right p (by omega)
    exact sample_of_fine f hT (fine p hp le) (fine T (hp.trans le) le_rfl)

end P2A.PowerCClosure
