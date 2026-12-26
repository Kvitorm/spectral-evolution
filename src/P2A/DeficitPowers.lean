import P2A.CollisionPowers
import P2A.Deficit

/-!
Deficit and joint additivity under changes of time unit. Every comparison is a
signed real difference. A multiplier is chosen before the full width limit.
-/

namespace P2A.DeficitPowers
open P2A.Core Filter Asymptotics
open P2A.RingGrowth (G)
open P2A.CriticalSequence (R)
open scoped Classical

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- A separate width limit for every fixed positive depth. -/
def AllDepths : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (fun n => G f ⟨r⟩ n - (r : ℝ) * G f ⟨1⟩ n) =o[atTop] (fun n => R f ^ n)

/-- Compare missing outputs at depths p*k and p. -/
def Comparison (p k : ℕ) : Prop :=
  (fun n => G f ⟨p * k⟩ n - (k : ℝ) * G f ⟨p⟩ n) =o[atTop] (fun n => R f ^ n)

/-- Multipliers may depend on the threshold but are independent of the width. -/
def UnboundedSamples (p : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Comparison f p k

/-- One sample controls all positive depths through its product depth.
The auxiliary family uses the identity at index zero, outside the ring domain. -/
theorem through (hR : 0 < R f) (p k : ℕ) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (small : Comparison f p k) (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ p * k) :
    (fun n => G f ⟨r⟩ n - (r : ℝ) * G f ⟨1⟩ n) =o[atTop] (fun n => R f ^ n) := by
  let g (n : ℕ) : (Fin n → A) → (Fin n → A) :=
    if hn : 0 < n then f.onRing ⟨n, hn⟩ else id
  have agree (a b m : ℕ) :
      (fun n => G f ⟨a⟩ n - (m : ℝ) * G f ⟨b⟩ n) =ᶠ[atTop]
        (fun n => Deficit.G (g n) a - (m : ℝ) * Deficit.G (g n) b) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [G, Deficit.G, g, dif_pos hn]
  have pos : ∀ᶠ n : ℕ in atTop, 0 < R f ^ n := Eventually.of_forall (pow_pos hR)
  unfold Comparison at small
  have hs := small.congr' (agree (p * k) p k) (EventuallyEq.refl _ _)
  have fine := Deficit.powerG_signed_isLittleO (X := fun n : ℕ => Fin n → A)
    g hp hk rfl pos hs r hr ht
  exact fine.congr' (agree r 1 r).symm (EventuallyEq.refl _ _)

/-- Only one sufficiently large fixed multiplier is needed for each r. -/
theorem of_unbounded (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p)
    (samples : UnboundedSamples f p) : AllDepths f := by
  intro r hr
  obtain ⟨k, hrk, hk, small⟩ := samples r
  exact through f hR p k hp hk small r hr (hrk.trans (Nat.le_mul_of_pos_left k hp))

/-- Subtract k copies of the error at p from the error at p*k.
This direction uses only the algebra of the two comparisons. -/
theorem all_samples (p : ℕ) (hp : 1 ≤ p) (fine : AllDepths f) :
    ∀ k : ℕ, 1 ≤ k → Comparison f p k := by
  intro k hk
  have top := fine (p * k) (Nat.mul_pos hp hk)
  have base := fine p hp
  have e : (fun n => G f ⟨p * k⟩ n - (k : ℝ) * G f ⟨p⟩ n) =
      (fun n => (G f ⟨p * k⟩ n - ((p * k : ℕ) : ℝ) * G f ⟨1⟩ n) -
        (k : ℝ) * (G f ⟨p⟩ n - (p : ℝ) * G f ⟨1⟩ n)) := by
    funext n
    rw [Nat.cast_mul]
    ring
  unfold Comparison
  rw [e]
  exact top.sub (base.const_mul_left (k : ℝ))

/-- All fixed depths, all positive multipliers and unbounded samples are equivalent. -/
theorem sampling_iff (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p) :
    (AllDepths f ↔ ∀ k : ℕ, 1 ≤ k → Comparison f p k) ∧
    ((∀ k : ℕ, 1 ≤ k → Comparison f p k) ↔ UnboundedSamples f p) ∧
    (AllDepths f ↔ UnboundedSamples f p) := by
  have full := all_samples f p hp
  have back := of_unbounded f hR p hp
  have cofinal : (∀ k : ℕ, 1 ≤ k → Comparison f p k) → UnboundedSamples f p := by
    intro h N
    exact ⟨N + 2, by omega, by omega, h _ (by omega)⟩
  exact ⟨⟨full, fun h => back (cofinal h)⟩,
    ⟨cofinal, fun h => full (back h)⟩, ⟨fun h => cofinal (full h), back⟩⟩

/-- Empty fibers agree at the product depth for the actual powered rule.
At width zero the two sequence values are both zero by definition. -/
theorem deficit_power (p : ℕ) (hp : 1 ≤ p) (k : ℕ) :
    G (Iterate.rule f ⟨p⟩ hp) ⟨k⟩ = G f ⟨p * k⟩ := by
  funext n
  by_cases hn : 0 < n
  · rw [G, dif_pos hn, G, dif_pos hn, Iterate.onRing]
    simp only [Fib.deficit, Fib.bin, Fib.size, Rule.ringAt, Function.iterate_mul]
  · simp only [G, dif_neg hn]

/-- Positivity and all-depth deficit additivity transfer to the powered rule.
The additivity equivalence also recovers the original rule from the power. -/
theorem power_iff (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p) :
    0 < R (Iterate.rule f ⟨p⟩ hp) ∧
      (AllDepths f ↔ AllDepths (Iterate.rule f ⟨p⟩ hp)) := by
  refine ⟨(CollisionPowers.radius_power f p hp).symm ▸ hR, ?_⟩
  refine (sampling_iff f hR p hp).1.trans ?_
  simp only [AllDepths, Comparison, deficit_power, CollisionPowers.radius_power, Nat.mul_one]

/-- Both statistics have their respective comparisons at every fixed positive depth. -/
def Joint : Prop := CollisionPowers.AllDepths f ∧ AllDepths f

/-- For each threshold a single fixed k witnesses both sampled comparisons. -/
def JointSamples (p : ℕ) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ CollisionPowers.Comparison f p k ∧ Comparison f p k

/-- Joint additivity is invariant in both directions with the same positive scale. -/
theorem joint_power_iff (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p) :
    0 < R (Iterate.rule f ⟨p⟩ hp) ∧ (Joint f ↔ Joint (Iterate.rule f ⟨p⟩ hp)) :=
  ⟨(power_iff f hR p hp).1,
    and_congr (CollisionPowers.power_iff f hR p hp).2 (power_iff f hR p hp).2⟩

/-- Shared unbounded samples suffice. Even separate unbounded families give
shared samples by recovering both full comparisons first. -/
theorem joint_sampling_iff (hR : 0 < R f) (p : ℕ) (hp : 1 ≤ p) :
    (Joint f ↔ JointSamples f p) ∧
    (Joint f ↔ ∀ k : ℕ, 1 ≤ k → CollisionPowers.Comparison f p k ∧ Comparison f p k) ∧
    ((CollisionPowers.UnboundedSamples f p ∧ UnboundedSamples f p) ↔ JointSamples f p) := by
  have C := CollisionPowers.sampling_iff f hR p hp
  have D := sampling_iff f hR p hp
  have full : Joint f ↔ ∀ k : ℕ, 1 ≤ k →
      CollisionPowers.Comparison f p k ∧ Comparison f p k := by
    constructor
    · exact fun h k hk => ⟨C.1.mp h.1 k hk, D.1.mp h.2 k hk⟩
    · exact fun h => ⟨C.1.mpr (fun k hk => (h k hk).1), D.1.mpr (fun k hk => (h k hk).2)⟩
  have split : Joint f ↔ CollisionPowers.UnboundedSamples f p ∧ UnboundedSamples f p :=
    and_congr C.2.2 D.2.2
  have shared : Joint f ↔ JointSamples f p := by
    constructor
    · intro h N
      exact ⟨N + 2, by omega, by omega, full.mp h _ (by omega)⟩
    · intro h
      apply split.mpr
      constructor
      · intro N
        obtain ⟨k, ge, hk, hc, _⟩ := h N
        exact ⟨k, ge, hk, hc⟩
      · intro N
        obtain ⟨k, ge, hk, _, hd⟩ := h N
        exact ⟨k, ge, hk, hd⟩
  exact ⟨shared, full, split.symm.trans shared⟩

end P2A.DeficitPowers
