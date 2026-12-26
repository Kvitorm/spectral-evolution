import MatrixProbe
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-! Positive real left and right eigenvectors of a finite natural matrix.
Rows are sources. The positive return condition includes equal indices. -/

open Matrix Filter
open scoped Matrix.Norms.Operator NNReal Topology
namespace P2A.Positive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "R[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) A
local notation "C[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A

/-- The complex radius has a finite real representative, even on the empty type. -/
theorem radius_ne_top (A : Matrix ι ι ℕ) :
    spectralRadius ℂ C[A] ≠ ⊤ := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    letI := h
    simp
  | inr h =>
    letI := h
    obtain ⟨_, _, hz⟩ := spectrum.exists_nnnorm_eq_spectralRadius C[A]
    rw [← hz]
    exact ENNReal.coe_ne_top

/-- The power of the real cast is entrywise the real cast of the power. -/
theorem power_entry (A : Matrix ι ι ℕ) (k : ℕ) (i j : ι) :
    (R[A] ^ k) i j = ((A ^ k) i j : ℝ) := by
  rw [← map_pow]
  rfl

/-- Select one witnessing length per ordered pair, then sum the corresponding
powers. This commuting matrix has strictly positive entries even in the periodic case. -/
theorem positive_sum (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) :
    ∃ Q : Matrix ι ι ℝ, (∀ i j, 0 < Q i j) ∧ R[A] * Q = Q * R[A] := by
  let n := fun i j => Classical.choose (reach i j)
  have h (i j : ι) : 0 < (A ^ n i j) i j := (Classical.choose_spec (reach i j)).2
  refine ⟨∑ i, ∑ j, R[A] ^ n i j, ?_, ?_⟩
  · intro i j
    simp only [Matrix.sum_apply, power_entry]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg (fun b _ => Nat.cast_nonneg ((A ^ n a b) i j)))
      (Finset.mem_univ i))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun b _ => Nat.cast_nonneg ((A ^ n i b) i j)) (Finset.mem_univ j))
    exact_mod_cast h i j
  · simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (Commute.refl R[A]).pow_right (n i j) |>.eq


theorem empty_radius [IsEmpty ι] (A : Matrix ι ι ℕ) :
    spectralRadius ℂ C[A] = 0 :=
  spectrum.SpectralRadius.of_subsingleton _

/-- For a one-vertex block with no edge the return condition actually fails. -/
theorem singleton_no_loop [Unique ι] (A : Matrix ι ι ℕ) (h : A default default = 0) :
    spectralRadius ℂ C[A] = 0 ∧
    ¬ (∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) := by
  have hz : A = 0 := by
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    exact h
  subst A
  refine ⟨by rw [map_zero, spectrum.spectralRadius_zero], ?_⟩
  intro reach
  obtain ⟨n, hn, he⟩ := reach default default
  rw [zero_pow hn.ne'] at he
  exact lt_irrefl _ he

variable [Nonempty ι]

/-- An eigenvector at an extremal complex eigenvalue gives a nonzero
nonnegative vector satisfying the lower comparison inequality. -/
theorem modulus (A : Matrix ι ι ℕ) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      ∀ i, (spectralRadius ℂ C[A]).toReal * u i ≤ (R[A] *ᵥ u) i := by
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius C[A]
  rw [← Matrix.spectrum_toLin'] at hz
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hz).exists_hasEigenvector
  have ex : C[A] *ᵥ x = z • x := hx.apply_eq_smul
  refine ⟨fun i => ‖x i‖, fun _ => norm_nonneg _, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2
    exact ⟨i, norm_pos_iff.mpr hi⟩
  · intro i
    rw [← he, ENNReal.coe_toReal, coe_nnnorm, ← norm_mul]
    change ‖(z • x) i‖ ≤ _
    rw [← ex]
    change ‖∑ j, (A i j : ℂ) * x j‖ ≤ ∑ j, (A i j : ℝ) * ‖x j‖
    simpa only [norm_mul, Complex.norm_natCast] using
      norm_sum_le (Finset.univ : Finset ι) (fun j => (A i j : ℂ) * x j)

/-- Compare a positive subeigenvector against the maximal row growth of A.
No left eigenvector is used in this bound. -/
theorem growth_bound (A : Matrix ι ι ℕ) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (s : ℝ) (hs : 0 ≤ s) (sub : ∀ i, s * v i ≤ (R[A] *ᵥ v) i) :
    s ≤ (spectralRadius ℂ C[A]).toReal := by
  have lower (k : ℕ) : ∀ i, s ^ k * v i ≤ ((R[A] ^ k) *ᵥ v) i := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [pow_succ, pow_succ', ← Matrix.mulVec_mulVec, mul_assoc]
      calc
        s ^ k * (s * v i) ≤ s ^ k * (R[A] *ᵥ v) i :=
          mul_le_mul_of_nonneg_left (sub i) (pow_nonneg hs _)
        _ = (R[A] *ᵥ (s ^ k • v)) i := by rw [Matrix.mulVec_smul]; rfl
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg (A i j))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hrow (k : ℕ) : s ^ k ≤ ∑ j, ((A ^ k) i j : ℝ) := by
    apply le_of_mul_le_mul_right _ (hv i)
    refine (lower k i).trans ?_
    rw [Finset.sum_mul]
    simp only [Matrix.mulVec, dotProduct, power_entry]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (Nat.cast_nonneg _)
  have hh : ENNReal.ofReal s ≤ spectralRadius ℂ C[A] := by
    apply ge_of_tendsto (P2A.MatrixProbe.countGrowth A)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    apply ENNReal.ofReal_le_ofReal
    have hb : s ^ k ≤ (↑(Finset.univ.sup fun a => ∑ j, ((A ^ k) a j : ℝ≥0)) : ℝ) := by
      refine (hrow k).trans ?_
      have hu := Finset.le_sup (f := fun a => ∑ j, ((A ^ k) a j : ℝ≥0)) (Finset.mem_univ i)
      simpa only [NNReal.coe_sum, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr hu
    rw [one_div]
    exact (Real.pow_rpow_inv_natCast hs hk.ne').symm.le.trans
      (Real.rpow_le_rpow (pow_nonneg hs _) hb (by positivity))
  simpa only [ENNReal.toReal_ofReal hs] using ENNReal.toReal_mono (radius_ne_top A) hh

/-- Any strict coordinate of a lower comparison against the radius would
propagate to every coordinate after applying the positive commuting matrix. -/
theorem right_vector (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ R[A] *ᵥ v = (spectralRadius ℂ C[A]).toReal • v := by
  let r := (spectralRadius ℂ C[A]).toReal
  obtain ⟨Q, pos, comm⟩ := positive_sum A reach
  obtain ⟨u, hu, ⟨j, hj⟩, lower⟩ := modulus A
  let v := Q *ᵥ u
  have hv (i : ι) : 0 < v i :=
    Finset.sum_pos' (fun k _ => mul_nonneg (pos i k).le (hu k))
      ⟨j, Finset.mem_univ j, mul_pos (pos i j) hj⟩
  have hvA : R[A] *ᵥ v = Q *ᵥ (R[A] *ᵥ u) := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, comm, Matrix.mulVec_mulVec]
  refine ⟨v, hv, ?_⟩
  have huA : R[A] *ᵥ u = r • u := by
    by_contra h
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h
    have strict : r * u a < (R[A] *ᵥ u) a := lt_of_le_of_ne (lower a) (Ne.symm ha)
    have slack (i : ι) : r * v i < (R[A] *ᵥ v) i := by
      rw [hvA]
      change (r • (Q *ᵥ u)) i < _
      rw [← Matrix.mulVec_smul]
      exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (lower k) (pos i k).le)
        ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left strict (pos i a)⟩
    let f := fun i => (R[A] *ᵥ v) i / v i
    obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    have lt : r < f b := (lt_div_iff₀ (hv b)).mpr (slack b)
    have h0 : 0 ≤ r := ENNReal.toReal_nonneg
    exact lt.not_ge (growth_bound A v hv (f b) (h0.trans lt.le)
      (fun i => (le_div_iff₀ (hv i)).mp (hb i (Finset.mem_univ i))))
  rw [hvA, huA, Matrix.mulVec_smul]

theorem radius_pos (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) :
    0 < (spectralRadius ℂ C[A]).toReal := by
  obtain ⟨v, hv, he⟩ := right_vector A reach
  refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
  intro h
  rw [← h, zero_smul] at he
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨n, hn, hpow⟩ := reach i i
  have hp : 0 < ((R[A] ^ n) *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, power_entry]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j).le)
      ⟨i, Finset.mem_univ i, mul_pos (by exact_mod_cast hpow) (hv i)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_zero] at hp
  exact lt_irrefl _ hp

/-- For a cyclic strongly connected natural adjacency, the same finite positive
complex spectral radius admits both positive real eigenvectors. -/
theorem positive_eigenvectors (A : Matrix ι ι ℕ)
    (reach : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (A ^ n) i j) :
    spectralRadius ℂ C[A] ≠ ⊤ ∧ 0 < (spectralRadius ℂ C[A]).toReal ∧
    ∃ v u : ι → ℝ, (∀ i, 0 < v i) ∧ (∀ i, 0 < u i) ∧
      R[A] *ᵥ v = (spectralRadius ℂ C[A]).toReal • v ∧
      u ᵥ* R[A] = (spectralRadius ℂ C[A]).toReal • u := by
  obtain ⟨v, hv, he⟩ := right_vector A reach
  have rev : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (Aᵀ ^ n) i j := by
    intro i j
    obtain ⟨n, hn, h⟩ := reach j i
    exact ⟨n, hn, by rw [← Matrix.transpose_pow]; exact h⟩
  obtain ⟨u, hu, hl⟩ := right_vector Aᵀ rev
  change (R[A])ᵀ *ᵥ u = _ at hl
  rw [Matrix.mulVec_transpose] at hl
  have hdot : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  have h := Matrix.dotProduct_mulVec u R[A] v
  rw [he, hl, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  rw [← mul_right_cancel₀ hdot.ne' h] at hl
  exact ⟨radius_ne_top A, radius_pos A reach, v, u, hv, hu, he, hl⟩

end P2A.Positive
