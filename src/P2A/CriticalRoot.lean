import P2A.PerronSimple
import P2A.IntegerFactor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Multiplicity at a positive spectral bound

Removing zero roots preserves the multiplicity at every nonzero point. For
an irreducible block the positive bound contributes a single root exactly
when the block attains that bound. The lengths witnessing reachability
may depend on both vertices.
-/

namespace P2A.CriticalRoot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "C[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A

/-- The integer factor retains every nonzero complex root with multiplicity. -/
theorem factor_rootMultiplicity (A : Matrix ι ι ℕ) {z : ℂ} (hz : z ≠ 0) :
    ((IntegerFactor.factor A).map (Int.castRingHom ℂ)).rootMultiplicity z =
      (C[A]).charpoly.rootMultiplicity z := by
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, (IntegerFactor.factor_spec A).2.2,
    TraceAssembly.nonzeroRoots]
  exact Multiset.count_filter_of_pos hz

/-- A block contributes one copy of the positive bound exactly at criticality.
Positive-length reach includes the diagonal and does not require primitivity. -/
theorem rootMultiplicity [Nonempty ι] (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j)
    (R : ℝ) (hR : 0 < R) (bound : (spectralRadius ℂ C[A]).toReal ≤ R) :
    ((IntegerFactor.factor A).map (Int.castRingHom ℂ)).rootMultiplicity (R : ℂ) =
      if (spectralRadius ℂ C[A]).toReal = R then 1 else 0 := by
  rw [factor_rootMultiplicity A (Complex.ofReal_ne_zero.mpr hR.ne')]
  by_cases h : (spectralRadius ℂ C[A]).toReal = R
  · rw [if_pos h, ← h]
    exact PerronSimple.rootMultiplicity A reach
  · rw [if_neg h]
    apply Polynomial.rootMultiplicity_eq_zero
    intro hr
    have hs := Matrix.mem_spectrum_of_isRoot_charpoly hr
    have hn : (‖(R : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ C[A] :=
      le_iSup₂ (f := fun z : ℂ => fun _ : z ∈ spectrum ℂ C[A] =>
        (‖z‖₊ : ENNReal)) (R : ℂ) hs
    have hl := ENNReal.toReal_mono (Positive.radius_ne_top A) hn
    rw [ENNReal.coe_toReal, coe_nnnorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR] at hl
    exact h (le_antisymm bound hl)

end P2A.CriticalRoot
