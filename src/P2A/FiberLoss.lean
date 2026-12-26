import P2A.Defect
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Finite comparisons for missing outputs, ordered collisions and information loss. -/
namespace P2A.FiberLoss

open Finset P2A.Core P2A.Core.Fib

noncomputable section

/-- The contribution of an output of multiplicity d, in bits. -/
def bits (d : ℕ) : ℝ :=
  if d = 0 then 0 else (d : ℝ) * (Real.log d / Real.log 2)

/-- The natural logarithm is divided by log 2 before summing over outputs. -/
def L {X : Type*} [Fintype X] [DecidableEq X] (g : X → X) (t : ℕ) : ℝ :=
  ∑ y, bits (size g ⟨t⟩ y)

theorem bits_zero : bits 0 = 0 := by simp [bits]

theorem bits_one : bits 1 = 0 := by simp [bits]

-- At d ≥ 2, log(2/d) ≤ 2/d − 1 gives a lower bound with equality at 2.
private theorem log_lower {x : ℝ} (hx : 2 ≤ x) :
    2 * (x - 1) ≤ x * (Real.log x / Real.log 2) := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 / x by positivity)
  rw [Real.log_div (by norm_num) hx0.ne'] at h
  have hb := mul_le_mul_of_nonneg_right h hx0.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx0.ne', one_mul] at hb
  rw [← mul_div_assoc, le_div_iff₀ hp]
  nlinarith only [hb, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hu)]

/-- Bounds per output. Natural subtraction here is the positive excess. -/
theorem bits_bounds {d B : ℕ} (hd : d ≤ B) :
    2 * (↑(d - 1) : ℝ) ≤ bits d ∧
    bits d ≤ 2 * (Real.log B / Real.log 2) * (↑(d - 1) : ℝ) := by
  by_cases hz : d = 0
  · simp [hz, bits_zero]
  by_cases ho : d = 1
  · simp [ho, bits_one]
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle := Real.log_le_log hd0 (Nat.cast_le.mpr hd)
  rw [bits, if_neg hz, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  refine ⟨log_lower h2, ?_⟩
  have hpos : 0 ≤ Real.log B / Real.log 2 :=
    div_nonneg ((Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)).trans hle) hlog.le
  calc
    _ ≤ (d : ℝ) * (Real.log B / Real.log 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle hlog.le) hd0.le
    _ ≤ (2 * ((d : ℝ) - 1)) * (Real.log B / Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos
    _ = _ := by ring

variable {X : Type*} [Fintype X] [DecidableEq X] (g : X → X)

/-- Every input belongs to exactly one fiber. -/
theorem total_mass (t : ℕ) : (∑ y, size g ⟨t⟩ y) = Fintype.card X := by
  simpa [size] using sum_fiberwise univ (g^[t]) (fun _ => (1 : ℕ))

/-- The missing count equals the sum of the positive excesses.
At zero, natural subtraction gives precisely the required zero contribution. -/
theorem excess_eq_deficit (t : ℕ) :
    (∑ y, (size g ⟨t⟩ y - 1)) = deficit g ⟨t⟩ := by
  have h (n : ℕ) : n - 1 + 1 = n + (if n = 0 then 1 else 0) := by
    split <;> omega
  have he := sum_congr (s₁ := (univ : Finset X)) rfl (fun y _ => h (size g ⟨t⟩ y))
  rw [sum_add_distrib, sum_add_distrib, total_mass, sum_boole, Nat.cast_id] at he
  simpa [deficit, bin, Nat.add_comm] using he

theorem excess_positive (t : ℕ) :
    (∑ y : X with 0 < size g ⟨t⟩ y, (size g ⟨t⟩ y - 1)) = deficit g ⟨t⟩ := by
  rw [← excess_eq_deficit, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  split <;> omega

theorem deficit_cast (t : ℕ) :
    (deficit g ⟨t⟩ : ℝ) = ∑ y, (↑(size g ⟨t⟩ y - 1) : ℝ) := by
  rw [← excess_eq_deficit, Nat.cast_sum]

theorem collisions_cast (t : ℕ) :
    (collisions g ⟨t⟩ : ℝ) =
      ∑ y, (size g ⟨t⟩ y : ℝ) * ((size g ⟨t⟩ y : ℝ) - 1) := by
  unfold collisions
  rw [Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  cases size g ⟨t⟩ y <;> simp

theorem L_eq_centered (t : ℕ) : L g t = centered g ⟨t⟩ bits := by
  simp [L, centered, bits_one]

theorem deficit_zero_iff_iterate (t : ℕ) :
    deficit g ⟨t⟩ = 0 ↔ Function.Bijective (g^[t]) := by
  rw [← Finite.surjective_iff_bijective]
  simp [deficit, bin, card_eq_zero, filter_eq_empty_iff, Function.Surjective, size]

theorem deficit_zero_iff {t : ℕ} (ht : 1 ≤ t) :
    deficit g ⟨t⟩ = 0 ↔ Function.Bijective g := by
  rw [deficit_zero_iff_iterate]
  refine ⟨fun h => Finite.surjective_iff_bijective.mp ?_, fun h => h.iterate t⟩
  intro y
  obtain ⟨x, hx⟩ := h.2 y
  cases t with
  | zero => omega
  | succ t => exact ⟨g^[t] x, (Function.iterate_succ_apply' g t x).symm.trans hx⟩

/-- Real-valued comparison for missing outputs at positive depth. -/
theorem deficit_bounds_real {t : ℕ} (ht : 1 ≤ t) :
    (deficit g ⟨1⟩ : ℝ) ≤ (deficit g ⟨t⟩ : ℝ) ∧
    (deficit g ⟨t⟩ : ℝ) ≤ (t : ℝ) * deficit g ⟨1⟩ := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h : (deficit g ⟨j⟩ : ℝ) ≤ (deficit g ⟨j + 1⟩ : ℝ) := by
      change Deficit.G g j ≤ Deficit.G g (j + 1)
      rw [← sub_nonneg, Deficit.loss_eq_card]
      exact Nat.cast_nonneg _
    refine ⟨ih.1.trans h, (Defect.deficit_subadditive g j).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih.2 le_rfl

theorem deficit_bounds {t : ℕ} (ht : 1 ≤ t) :
    deficit g ⟨1⟩ ≤ deficit g ⟨t⟩ ∧ deficit g ⟨t⟩ ≤ t * deficit g ⟨1⟩ := by
  exact_mod_cast deficit_bounds_real g ht

/-- Both orders of each distinct pair are counted. -/
theorem collision_bounds {M t : ℕ} (hM : hasCap g M) (_ht : 1 ≤ t) :
    2 * deficit g ⟨t⟩ ≤ collisions g ⟨t⟩ ∧
    collisions g ⟨t⟩ ≤ M^t * deficit g ⟨t⟩ := by
  rw [← excess_eq_deficit, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun y _ => ?_
    by_cases h : 2 ≤ size g ⟨t⟩ y
    · exact Nat.mul_le_mul_right _ h
    · rw [show size g ⟨t⟩ y - 1 = 0 by omega]
      simp
  · exact sum_le_sum fun y _ => Nat.mul_le_mul_right _ (Defect.size_cap g hM t y)

theorem collision_bounds_real {M t : ℕ} (hM : hasCap g M) (ht : 1 ≤ t) :
    2 * (deficit g ⟨t⟩ : ℝ) ≤ (collisions g ⟨t⟩ : ℝ) ∧
    (collisions g ⟨t⟩ : ℝ) ≤ (M : ℝ)^t * (deficit g ⟨t⟩ : ℝ) := by
  exact_mod_cast collision_bounds g hM ht

/-- The same excess controls information loss in bits. -/
theorem loss_bounds {M t : ℕ} (hM : hasCap g M) (_ht : 1 ≤ t) :
    2 * (deficit g ⟨t⟩ : ℝ) ≤ L g t ∧
    L g t ≤ 2 * (Real.log ((M : ℝ)^t) / Real.log 2) * (deficit g ⟨t⟩ : ℝ) := by
  have h (y : X) := bits_bounds (Defect.size_cap g hM t y)
  rw [deficit_cast, mul_sum, mul_sum, ← Nat.cast_pow]
  exact ⟨sum_le_sum (fun y _ => (h y).1), sum_le_sum (fun y _ => (h y).2)⟩

/-- The three comparisons in a common scalar type. -/
theorem finite_bounds {M t : ℕ} (hM : hasCap g M) (ht : 1 ≤ t) :
    ((deficit g ⟨1⟩ : ℝ) ≤ (deficit g ⟨t⟩ : ℝ) ∧
      (deficit g ⟨t⟩ : ℝ) ≤ (t : ℝ) * deficit g ⟨1⟩) ∧
    (2 * (deficit g ⟨t⟩ : ℝ) ≤ (collisions g ⟨t⟩ : ℝ) ∧
      (collisions g ⟨t⟩ : ℝ) ≤ (M : ℝ)^t * (deficit g ⟨t⟩ : ℝ)) ∧
    (2 * (deficit g ⟨t⟩ : ℝ) ≤ L g t ∧
      L g t ≤ 2 * (Real.log ((M : ℝ)^t) / Real.log 2) * (deficit g ⟨t⟩ : ℝ)) :=
  ⟨deficit_bounds_real g ht, collision_bounds_real g hM ht, loss_bounds g hM ht⟩

end
end P2A.FiberLoss
