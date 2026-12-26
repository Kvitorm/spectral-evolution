import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace P2A.Scalar

open Finset

/-- Sum of the first j entries, starting at index one. -/
noncomputable def partialSum (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 j, x i

private theorem partialSum_succ (x : ℕ → ℝ) (i : ℕ) :
    partialSum x (i + 1) = partialSum x i + x (i + 1) :=
  sum_Icc_succ_top (by omega : 1 ≤ i + 1) x

/-- The discrepancy is a triangularly weighted sum of consecutive differences. -/
theorem powerIdentity (x : ℕ → ℝ) {p k T : ℕ}
    (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    partialSum x T - (k : ℝ) * partialSum x p =
      ∑ i ∈ Ico 1 T, min (((k : ℝ) - 1) * i) ((T : ℝ) - i) * (x (i + 1) - x i) := by
  have hpT : p ≤ T := hT ▸ Nat.le_mul_of_pos_right p (by omega : 0 < k)
  have hcast : (T : ℝ) = (p : ℝ) * k := by rw [hT, Nat.cast_mul]
  let L (i : ℕ) := ((k : ℝ) - 1) * (i * x i - partialSum x i)
  let R (i : ℕ) := partialSum x i + ((T : ℝ) - i) * x i
  -- The two differences telescope on opposite sides of the vertex p.
  symm
  rw [← sum_Ico_consecutive _ hp hpT]
  calc
    _ = (∑ i ∈ Ico 1 p, (L (i + 1) - L i)) +
        (∑ i ∈ Ico p T, (R (i + 1) - R i)) := by
      congr 1
      · refine sum_congr rfl ?_
        intro i hi
        have h : i * k ≤ T := hT ▸ Nat.mul_le_mul_right k (mem_Ico.mp hi).2.le
        have hc : (i : ℝ) * k ≤ (T : ℝ) := by exact_mod_cast h
        rw [min_eq_left (by linarith : ((k : ℝ) - 1) * i ≤ (T : ℝ) - i)]
        dsimp [L]
        rw [partialSum_succ, Nat.cast_add, Nat.cast_one]
        ring
      · refine sum_congr rfl ?_
        intro i hi
        have h : T ≤ i * k := hT ▸ Nat.mul_le_mul_right k (mem_Ico.mp hi).1
        have hc : (T : ℝ) ≤ (i : ℝ) * k := by exact_mod_cast h
        rw [min_eq_right (by linarith : (T : ℝ) - i ≤ ((k : ℝ) - 1) * i)]
        dsimp [R]
        rw [partialSum_succ, Nat.cast_add, Nat.cast_one]
        ring
    _ = _ := by
      rw [sum_Ico_sub L hp, sum_Ico_sub R hpT]
      have h1 : partialSum x 1 = x 1 := by simp [partialSum]
      dsimp [L, R]
      rw [h1, Nat.cast_one, hcast]
      ring

/-- For data nondecreasing on the sampled interval, every jump has weight at least one. -/
theorem powerLowerBound (x : ℕ → ℝ) {p k T : ℕ}
    (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (hx : MonotoneOn x (Set.Icc 1 T)) :
    x T - x 1 ≤ partialSum x T - (k : ℝ) * partialSum x p := by
  have hpT : p ≤ T := hT ▸ Nat.le_mul_of_pos_right p (by omega : 0 < k)
  rw [powerIdentity x hp hk hT, ← sum_Ico_sub x (hp.trans hpT)]
  refine sum_le_sum ?_
  intro i hi
  obtain ⟨h1, h2⟩ := mem_Ico.mp hi
  have hd : 0 ≤ x (i + 1) - x i :=
    sub_nonneg.mpr (hx ⟨h1, h2.le⟩ ⟨by omega, h2⟩ (Nat.le_succ i))
  have hw : 1 ≤ min (((k : ℝ) - 1) * i) ((T : ℝ) - i) := by
    refine le_min (one_le_mul_of_one_le_of_one_le ?_ ?_) ?_
    · have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · exact_mod_cast h1
    · have : (i : ℝ) + 1 ≤ T := by exact_mod_cast (show i + 1 ≤ T from h2)
      linarith
  exact le_mul_of_one_le_left hd hw

end P2A.Scalar
