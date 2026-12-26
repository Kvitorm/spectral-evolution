import P2A.Collar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entropy under forward recoding

Count distinct words over all lines and all integer offsets. An output
word and the right collar determine an input word. For fixed depth, the
resulting multiplicative count bound has zero cost per letter in the limit.
-/

namespace P2A.RecodedEntropy

open P2A.Core P2A.Collar Filter
open scoped Topology

universe u
variable {A : Type u}

/-- The number of length-`n` words with a witness at some spatial offset. -/
noncomputable def count (X : Set (Line A)) (n : ℕ) : ℕ :=
  Nat.card (language n X)

/-- Natural log per letter. Only positive lengths affect the limit. -/
noncomputable def rate (X : Set (Line A)) (n : ℕ) : ℝ :=
  Real.log (count X n : ℝ) / (n : ℝ)

theorem count_zero {X : Set (Line A)} (hX : X.Nonempty) : count X 0 = 1 := by
  obtain ⟨x, hx⟩ := hX
  refine Nat.card_eq_one_iff_unique.mpr ⟨?_, ⟨⟨readBlock 0 x 0, x, hx, 0, rfl⟩⟩⟩
  constructor
  intro v w
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

/-- A fixed shift of the input length does not change the limit, even
when the denominator continues to count only the output letters. -/
theorem shifted_rate {X : Set (Line A)} {h : ℝ}
    (lim : Tendsto (rate X) atTop (𝓝 h)) (d : ℕ) :
    Tendsto (fun n : ℕ => Real.log (count X (n + d) : ℝ) / (n : ℝ)) atTop (𝓝 h) := by
  have ratio : Tendsto (fun n : ℕ => ((n + d : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have aux := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add
      (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
    rw [add_zero] at aux
    apply aux.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [Nat.cast_add, add_div, div_self hn']
  have shifted := ((tendsto_add_atTop_iff_nat d).mpr lim).mul ratio
  rw [mul_one] at shifted
  apply shifted.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : ((n + d : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n + d)).ne'
  rw [rate, ← mul_div_assoc, div_mul_cancel₀ _ hn']

variable [Fintype A]

theorem count_pos {X : Set (Line A)} (hX : X.Nonempty) (n : ℕ) : 0 < count X n := by
  obtain ⟨x, hx⟩ := hX
  exact Nat.card_pos_iff.mpr ⟨⟨⟨readBlock n x 0, x, hx, 0, rfl⟩⟩, inferInstance⟩

/-- The surjection and the injection use exactly the declared span, also
for zero depth or zero length. No invariance or closure is required. -/
theorem count_bounds (f : Rule A) (j : ℕ) (X : Set (Line A)) (n : ℕ) :
    count (f.lineAt ⟨j⟩ '' X) n ≤ count X (n + j * f.span) ∧
    count X (n + j * f.span) ≤ count (f.lineAt ⟨j⟩ '' X) n * Fintype.card A ^ (j * f.span) := by
  let r : language (n + j * f.span) X → language n (f.lineAt ⟨j⟩ '' X) :=
    fun v => ⟨recode f j n v.val, by
      rw [← recode_language]
      exact ⟨v.val, v.property, rfl⟩⟩
  constructor
  · apply Nat.card_le_card_of_surjective r
    rintro ⟨y, hy⟩
    rw [← recode_language] at hy
    obtain ⟨v, hv, e⟩ := hy
    exact ⟨⟨v, hv⟩, Subtype.ext e⟩
  · let encode (v : language (n + j * f.span) X) := (r v, suffix n (j * f.span) v.val)
    calc
      _ ≤ Nat.card (language n (f.lineAt ⟨j⟩ '' X) × (Fin (j * f.span) → A)) := by
        apply Nat.card_le_card_of_injective encode
        intro v w e
        apply Subtype.ext
        apply recode_suffix_injective f j n
        exact congrArg (fun p => (p.1.val, p.2)) e
      _ = _ := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (j * f.span) → A),
          Fintype.card_pi_const]
        rfl

/-- Every fixed forward iterate preserves the log growth rate of the
language whenever the starting set is nonempty and has a real limit. -/
theorem image_entropy (f : Rule A) (j : ℕ) {X : Set (Line A)} (hX : X.Nonempty)
    {h : ℝ} (lim : Tendsto (rate X) atTop (𝓝 h)) :
    Tendsto (rate (f.lineAt ⟨j⟩ '' X)) atTop (𝓝 h) := by
  let d := j * f.span
  let K := Fintype.card A ^ d
  let Y := f.lineAt ⟨j⟩ '' X
  have hY : Y.Nonempty := hX.image _
  have pos : 0 < (K : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (lt_of_lt_of_le (by decide : 0 < 2) f.alphabet) d)
  have hi := shifted_rate lim d
  have lo := hi.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log (K : ℝ)))
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro n
    have nx : 0 < (count X (n + d) : ℝ) := Nat.cast_pos.mpr (count_pos hX _)
    have ny : 0 < (count Y n : ℝ) := Nat.cast_pos.mpr (count_pos hY _)
    have bound : (count X (n + d) : ℝ) ≤ (count Y n : ℝ) * (K : ℝ) := by
      exact_mod_cast (count_bounds f j X n).2
    have lg := Real.log_le_log nx bound
    rw [Real.log_mul ny.ne' pos.ne'] at lg
    change Real.log (count X (n + d) : ℝ) / n - Real.log (K : ℝ) / n ≤ rate Y n
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr lg) (Nat.cast_nonneg _)
  · intro n
    have ny : 0 < (count Y n : ℝ) := Nat.cast_pos.mpr (count_pos hY _)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Real.log_le_log ny (Nat.cast_le.mpr (count_bounds f j X n).1)

end P2A.RecodedEntropy
