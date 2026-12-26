import P2A.MissingWord
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Spatial block growth for arbitrary nonempty sets of two-sided lines.
All integer origins count. No dynamical or presentation hypotheses are needed. -/
namespace P2A.BlockEntropyLimit
open P2A.Core P2A.TwoSidedLabels P2A.MissingWord Filter Topology
universe u
variable {A : Type u} [Fintype A] (Y : Set (Line A))

/-- Any one line supplies a block at every length. -/
theorem count_pos (hne : Y.Nonempty) (n : ℕ) :
    0 < Nat.card (spatialBlocks Y n) := by
  classical
  obtain ⟨y,hy⟩ := hne
  rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  exact ⟨⟨block y 0 n, y, hy, 0, rfl⟩⟩

/-- The empty word is unique. -/
theorem count_zero (hne : Y.Nonempty) : Nat.card (spatialBlocks Y 0) = 1 := by
  classical
  have low := count_pos Y hne 0
  have high : Nat.card (spatialBlocks Y 0) ≤ 1 := by
    rw [Nat.card_eq_fintype_card]
    apply Fintype.card_le_one_iff.mpr
    intro x y
    exact Subtype.ext (funext fun i => Fin.elim0 i)
  omega

/-- Restrict each word to its two intervals. Both restrictions use the same
line, starting at the original origin and at that origin plus m. -/
theorem count_submultiplicative (m n : ℕ) :
    Nat.card (spatialBlocks Y (m+n)) ≤
      Nat.card (spatialBlocks Y m) * Nat.card (spatialBlocks Y n) := by
  classical
  let split : ↥(spatialBlocks Y (m+n)) → ↥(spatialBlocks Y m) × ↥(spatialBlocks Y n) :=
    fun b => (⟨fun i => b.val (Fin.castAdd n i), by
      obtain ⟨y,hy,a,eq⟩ := b.property
      exact ⟨y,hy,a,by rw [← eq]; rfl⟩⟩,
      ⟨fun j => b.val (Fin.natAdd m j), by
        obtain ⟨y,hy,a,eq⟩ := b.property
        refine ⟨y,hy,a + m,?_⟩
        rw [← eq]
        funext j
        simp [block, add_assoc]⟩)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Fintype.card_prod]
  apply Fintype.card_le_of_injective split
  intro b c heq
  apply Subtype.ext
  funext i
  refine Fin.addCases (m := m) (n := n) ?_ ?_ i
  · intro j
    exact congrFun (congrArg Subtype.val (congrArg Prod.fst heq)) j
  · intro j
    exact congrFun (congrArg Subtype.val (congrArg Prod.snd heq)) j

/-- Logarithms turn the split inequality into subadditivity. -/
theorem log_subadditive (hne : Y.Nonempty) :
    Subadditive (fun n => Real.log (Nat.card (spatialBlocks Y n) : ℝ)) := by
  intro m n
  have pos (k : ℕ) : 0 < (Nat.card (spatialBlocks Y k) : ℝ) :=
    Nat.cast_pos.mpr (count_pos Y hne k)
  have h := Real.log_le_log (pos (m+n)) (Nat.cast_le.mpr (count_submultiplicative Y m n))
  rw [Nat.cast_mul, Real.log_mul (pos m).ne' (pos n).ne'] at h
  exact h

/-- Only positive lengths enter the infimum. -/
noncomputable def entropy : ℝ :=
  sInf ((fun n : ℕ => Real.log (Nat.card (spatialBlocks Y n) : ℝ) / n) '' Set.Ici 1)

/-- The sequence runs through all lengths. Its value at zero is immaterial. -/
theorem entropy_limit (hne : Y.Nonempty) :
    Tendsto (fun n : ℕ => Real.log (Nat.card (spatialBlocks Y n) : ℝ) / n)
      atTop (𝓝 (entropy Y)) := by
  have sub := log_subadditive Y hne
  have lower : BddBelow (Set.range (fun n : ℕ =>
      Real.log (Nat.card (spatialBlocks Y n) : ℝ) / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast
      (show 1 ≤ Nat.card (spatialBlocks Y n) from count_pos Y hne n))) (Nat.cast_nonneg n)
  simpa only [Subadditive.lim, entropy] using sub.tendsto_lim lower

/-- A fixed factor contributes log K / n, which vanishes at infinity. -/
theorem entropy_le_log (hne : Y.Nonempty) {K θ : ℝ} (hK : 0 < K) (ht : 0 < θ)
    (bound : ∀ n : ℕ, (Nat.card (spatialBlocks Y n) : ℝ) ≤ K * θ ^ n) :
    entropy Y ≤ Real.log θ := by
  have small : Tendsto (fun n : ℕ => Real.log K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have upper : Tendsto (fun n : ℕ => Real.log K / (n : ℝ) + Real.log θ)
      atTop (𝓝 (Real.log θ)) := by
    simpa using small.add_const (Real.log θ)
  apply le_of_tendsto_of_tendsto (entropy_limit Y hne) upper
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := Real.log_le_log (Nat.cast_pos.mpr (count_pos Y hne n)) (bound n)
  rw [Real.log_mul hK.ne' (pow_pos ht n).ne', Real.log_pow] at h
  apply (div_le_div_of_nonneg_right h hn'.le).trans
  rw [add_div, mul_comm (n : ℝ), mul_div_assoc, div_self hn'.ne', mul_one]

/-- Strict entropy comparison conditional on an exponential block bound. -/
theorem entropy_lt_log (hne : Y.Nonempty) {K θ s : ℝ} (hK : 0 < K) (ht : 0 < θ)
    (gap : θ < s)
    (bound : ∀ n : ℕ, (Nat.card (spatialBlocks Y n) : ℝ) ≤ K * θ ^ n) :
    entropy Y < Real.log s :=
  lt_of_le_of_lt (entropy_le_log Y hne hK ht bound) (Real.log_lt_log ht gap)

end P2A.BlockEntropyLimit
