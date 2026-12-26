import P2A.ConvexBridge

/-! Complex root multiplicities in the literal layers and at full depth. -/

namespace P2A.LayerMultiplicity

open P2A.Core P2A.LayerTrace Polynomial
open P2A.StackDivisibility (depthMultiplicity P_monic)

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- Root multiplicity of the integer layer factor after mapping it to ℂ[X]. -/
noncomputable def m (j : ℕ) (z : ℂ) : ℕ :=
  ((H f j).map (Int.castRingHom ℂ)).rootMultiplicity z

/-- At any fixed nonzero point the multiplicities are nondecreasing
from layer one onward. -/
theorem m_mono (j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) (z : ℂ) (_hz : z ≠ 0) :
    m f j z ≤ m f k z := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    obtain ⟨q, hq⟩ := ConvexBridge.H_dvd f k (hj.trans hk)
    have hm : (H f (k + 1)).Monic := by
      rw [H_pos f _ (Nat.succ_pos k)]
      exact (IntegerFactor.factor_spec _).1
    have hn := (hm.map (Int.castRingHom ℂ)).ne_zero
    apply ih.trans
    unfold m
    rw [hq, Polynomial.map_mul] at hn ⊢
    rw [rootMultiplicity_mul hn]
    exact Nat.le_add_right _ _

/-- At depth zero the sum is empty. At depth t the indices are 1 through t. -/
theorem depthMultiplicity_sum (t : ℕ) (z : ℂ) :
    depthMultiplicity f t z = ∑ i ∈ Finset.range t, m f (i + 1) z := by
  induction t with
  | zero =>
    unfold depthMultiplicity
    rw [P_zero, Polynomial.map_one, Finset.range_zero, Finset.sum_empty]
    -- The multiplicity of 1 equals twice itself by the product rule.
    have hn : (1 : ℂ[X]) * 1 ≠ 0 := mul_ne_zero one_ne_zero one_ne_zero
    have h := rootMultiplicity_mul (x := z) hn
    rw [one_mul] at h
    exact Nat.add_left_cancel ((Nat.add_zero _).trans h).symm
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold depthMultiplicity m
    have hn := ((P_monic f (k + 1)).map (Int.castRingHom ℂ)).ne_zero
    rw [P_succ, Polynomial.map_mul] at hn ⊢
    rw [rootMultiplicity_mul hn]

/-- A nonzero root at the first layer persists at all positive indices. -/
theorem m_pos (j : ℕ) (hj : 1 ≤ j) (z : ℂ) (hz : z ≠ 0)
    (h₁ : 1 ≤ m f 1 z) : 1 ≤ m f j z :=
  h₁.trans (m_mono f 1 j le_rfl hj z hz)

end P2A.LayerMultiplicity
