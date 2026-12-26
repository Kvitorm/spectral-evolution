import P2A.Positive
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Algebraic simplicity at the Perron root

The reach condition allows a different positive length for every ordered pair.
The argument first identifies the real eigenspace by comparison at one coordinate.
A positive left eigenvector then rules out longer Jordan chains. Injectivity of
the inclusion into ℂ preserves the resulting characteristic root multiplicity.
-/

open Matrix
open scoped Matrix.Norms.Operator

namespace P2A.PerronSimple

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "R[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) A
local notation "C[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A

omit [Nonempty ι] in
/-- A nonnegative eigenvector vanishing somewhere must vanish everywhere. -/
theorem zero_of_vanishing (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j)
    {r : ℝ} {z : ι → ℝ} (hz : ∀ k, 0 ≤ z k)
    (he : R[A] *ᵥ z = r • z) (i : ι) (hi : z i = 0) : z = 0 := by
  have hp (n : ℕ) : (R[A] ^ n) *ᵥ z = (r ^ n) • z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ih,
        smul_smul, ← pow_succ']
  funext j
  by_contra hj
  have hj' : 0 < z j := lt_of_le_of_ne (hz j) (Ne.symm hj)
  obtain ⟨n, _, hn⟩ := reach i j
  have hpos : 0 < ((R[A] ^ n) *ᵥ z) i := by
    apply Finset.sum_pos'
    · intro k _
      apply mul_nonneg _ (hz k)
      change 0 ≤ (R[A] ^ n) i k
      rw [Positive.power_entry]
      exact Nat.cast_nonneg _
    · refine ⟨j, Finset.mem_univ _, mul_pos ?_ hj'⟩
      change 0 < (R[A] ^ n) i j
      rw [Positive.power_entry]
      exact Nat.cast_pos.mpr hn
  rw [hp, Pi.smul_apply, hi, smul_zero] at hpos
  exact lt_irrefl _ hpos

/-- Comparing against a positive eigenvector at a maximal ratio identifies
the entire real eigenspace, including signed eigenvectors. -/
theorem eigenspace_eq_span (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j)
    {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i) (he : R[A] *ᵥ v = r • v) :
    Module.End.eigenspace (R[A]).mulVecLin r = Submodule.span ℝ {v} := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
      (fun k => x k / v k) Finset.univ_nonempty
    let t := x i / v i
    have hnonneg (k : ι) : 0 ≤ (t • v - x) k :=
      sub_nonneg.mpr ((div_le_iff₀ (hv k)).mp (hi k (Finset.mem_univ k)))
    have hzero : (t • v - x) i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (hv i).ne')
    have hdiff : R[A] *ᵥ (t • v - x) = r • (t • v - x) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he, hx, smul_sub, smul_comm t r]
    exact ⟨t, sub_eq_zero.mp (zero_of_vanishing A reach hnonneg hdiff i hzero)⟩
  · rintro ⟨t, rfl⟩
    rw [Matrix.mulVec_smul, he, smul_comm t r]

omit [Nonempty ι] [DecidableEq ι] in
/-- A left eigenvector pairing nontrivially with the generator prevents
the image of the shifted matrix from meeting its kernel nontrivially. -/
theorem maxGenEigenspace_eq_span (B : Matrix ι ι ℝ) (r : ℝ) (v u : ι → ℝ)
    (hspan : Module.End.eigenspace B.mulVecLin r = Submodule.span ℝ {v})
    (hl : u ᵥ* B = r • u) (hpair : u ⬝ᵥ v ≠ 0) :
    Module.End.maxGenEigenspace B.mulVecLin r = Submodule.span ℝ {v} := by
  let T : Module.End ℝ (ι → ℝ) := B.mulVecLin - r • 1
  have shift (x : ι → ℝ) : T x = B *ᵥ x - r • x := rfl
  have hker (x : ι → ℝ) : T x = 0 ↔ x ∈ Module.End.eigenspace B.mulVecLin r := by
    rw [shift, sub_eq_zero, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  have cancel (y : ι → ℝ) (hy : T (T y) = 0) : T y = 0 := by
    have hm := (hker _).mp hy
    rw [hspan, Submodule.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    have hz : u ⬝ᵥ T y = 0 := by
      rw [shift, dotProduct_sub, Matrix.dotProduct_mulVec, hl, smul_dotProduct,
        dotProduct_smul, sub_self]
    rw [← hc, dotProduct_smul, smul_eq_mul] at hz
    rw [← hc, (mul_eq_zero.mp hz).resolve_right hpair, zero_smul]
  rw [← hspan]
  refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
  intro x hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  clear hx
  change (T ^ k) x = 0 at hk
  rw [← hker]
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hk
    rw [hk, map_zero]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    exact cancel x (ih hk)

/-- Algebraic simplicity over ℝ. The multiplicity is the dimension of the
maximal generalized eigenspace, so geometric simplicity alone is insufficient. -/
theorem real_rootMultiplicity (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) :
    (R[A]).charpoly.rootMultiplicity (spectralRadius ℂ C[A]).toReal = 1 := by
  obtain ⟨_, _, v, u, hv, hu, he, hl⟩ := Positive.positive_eigenvectors A reach
  have hpair : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  have hne : v ≠ 0 := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hv i).ne' (congrFun h i)
  rw [← Matrix.charpoly_mulVecLin, ← LinearMap.finrank_maxGenEigenspace_eq,
    maxGenEigenspace_eq_span _ _ v u (eigenspace_eq_span A reach hv he) hl hpair.ne',
    finrank_span_singleton hne]

/-- The complex characteristic polynomial has a simple root at the real
spectral radius embedded in ℂ, without any assumption of aperiodicity. -/
theorem rootMultiplicity (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) :
    (C[A]).charpoly.rootMultiplicity ((spectralRadius ℂ C[A]).toReal : ℂ) = 1 := by
  have hcast : (R[A]).map Complex.ofRealHom = C[A] := by
    ext i j
    change (((A i j : ℝ) : ℂ)) = (A i j : ℂ)
    exact Complex.ofReal_natCast _
  have h := Polynomial.eq_rootMultiplicity_map (p := (R[A]).charpoly)
    (f := Complex.ofRealHom) Complex.ofReal_injective (spectralRadius ℂ C[A]).toReal
  rw [← Matrix.charpoly_map, hcast] at h
  exact h.symm.trans (real_rootMultiplicity A reach)

end P2A.PerronSimple
