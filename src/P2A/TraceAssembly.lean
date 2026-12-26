import MatrixProbe
import PrimaryTrace
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! Power traces and the nonzero characteristic roots of finite complex matrices. -/

open Matrix Polynomial
namespace P2A.TraceAssembly

/-- Resolve the identity into primary projections. Only roots can support a component. -/
theorem end_trace_pow {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (k : ℕ) :
    LinearMap.trace ℂ V (T ^ k) = (T.charpoly.roots.map fun z => z ^ k).sum := by
  classical
  let E := T.maxGenEigenspace
  letI : DirectSum.Decomposition E :=
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      T.independent_maxGenEigenspace T.iSup_maxGenEigenspace_eq_top).chooseDecomposition E
  let P : ∀ z, V →ₗ[ℂ] E z := fun z =>
    (DirectSum.component ℂ ℂ (fun i => ↥(E i)) z).comp
      (DirectSum.decomposeLinearEquiv E).toLinearMap
  have resolve : (∑ z ∈ T.charpoly.roots.toFinset, (E z).subtype.comp (P z)) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change (∑ z ∈ T.charpoly.roots.toFinset, (DirectSum.decompose E x z : V)) = x
    refine Eq.trans ?_ (DirectSum.sum_support_decompose E x)
    symm
    refine Finset.sum_subset ?_ (fun z _ hz => ?_)
    · intro z hz
      by_contra hn
      have hb : E z = ⊥ := Submodule.finrank_eq_zero.mp (by
        unfold E
        rw [LinearMap.finrank_maxGenEigenspace_eq, ← Polynomial.count_roots]
        exact Multiset.count_eq_zero_of_notMem (by simpa using hn))
      apply (DFinsupp.mem_support_iff.mp hz)
      apply Subtype.ext
      have hx : (DirectSum.decompose E x z : V) ∈ (⊥ : Submodule ℂ V) :=
        hb.le (DirectSum.decompose E x z).property
      rw [Submodule.mem_bot] at hx
      exact hx
    · rw [not_iff_not.mpr DFinsupp.mem_support_iff, not_not] at hz
      rw [hz]
      rfl
  rw [Finset.sum_multiset_map_count]
  have expand : T ^ k = ∑ z ∈ T.charpoly.roots.toFinset,
      ((T ^ k).comp (E z).subtype).comp (P z) := by
    simp_rw [LinearMap.comp_assoc]
    conv_lhs => rw [← LinearMap.comp_id (T ^ k), ← resolve]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [expand, map_sum]
  refine Finset.sum_congr rfl ?_
  intro z _
  have h : ∀ x ∈ E z, T x ∈ E z :=
    fun _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) z hx
  let U : Module.End ℂ (E z) := T.restrict h
  have nil : IsNilpotent (U - algebraMap ℂ (Module.End ℂ (E z)) z) := by
    exact T.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap z
  have back : (P z).comp ((T ^ k).comp (E z).subtype) = U ^ k := by
    dsimp only [U]
    rw [Module.End.pow_restrict k h]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_same E
      (Module.End.pow_apply_mem_of_forall_mem k h x.val x.property)
  rw [LinearMap.trace_comp_comm', back, MatrixProbe.primaryTrace U z nil,
    nsmul_eq_mul, Polynomial.count_roots]
  unfold E
  rw [LinearMap.finrank_maxGenEigenspace_eq]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Algebraic multiplicity, including the full contribution of defective blocks. -/
theorem trace_pow (A : Matrix ι ι ℂ) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map fun z => z ^ k).sum := by
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, end_trace_pow, Matrix.charpoly_toLin']

/-- Remove only zero, retaining every occurrence of each other root. -/
noncomputable def nonzeroRoots (A : Matrix ι ι ℂ) : Multiset ℂ :=
  A.charpoly.roots.filter (· ≠ 0)

theorem trace_pow_pos (A : Matrix ι ι ℂ) {k : ℕ} (hk : 0 < k) :
    (A ^ k).trace = ((nonzeroRoots A).map fun z => z ^ k).sum := by
  rw [trace_pow, nonzeroRoots]
  generalize A.charpoly.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    by_cases hz : z = 0
    · simp [hz, zero_pow hk.ne', ih]
    · simp [hz, ih]

/-- All positive widths suffice. The index types need not have the same cardinality. -/
theorem recover (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = (B ^ k).trace) :
    nonzeroRoots A = nonzeroRoots B := by
  apply MatrixProbe.moments
  intro k
  rw [← trace_pow, ← trace_pow]
  exact h _ (Nat.succ_pos _)

theorem trace_iff (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (∀ k : ℕ, 0 < k → (A ^ k).trace = (B ^ k).trace) ↔
      nonzeroRoots A = nonzeroRoots B := by
  refine ⟨recover A B, fun h k hk => ?_⟩
  rw [trace_pow_pos A hk, trace_pow_pos B hk, h]

/-- Canonical complex monic product after discarding zero roots. -/
noncomputable def factor (A : Matrix ι ι ℂ) : ℂ[X] :=
  ((nonzeroRoots A).map fun z => X - C z).prod

theorem factor_eq (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (h : ∀ k : ℕ, 0 < k → (A ^ k).trace = (B ^ k).trace) :
    factor A = factor B := by
  unfold factor
  rw [recover A B h]

/-- The discarded factor is exactly X to its algebraic multiplicity. -/
theorem charpoly_split (A : Matrix ι ι ℂ) :
    A.charpoly = X ^ (A.charpoly.rootMultiplicity 0) * factor A := by
  have split : A.charpoly.roots =
      Multiset.replicate (A.charpoly.roots.count 0) 0 + nonzeroRoots A := by
    rw [← Multiset.filter_eq', nonzeroRoots]
    exact (Multiset.filter_add_not (· = 0) A.charpoly.roots).symm
  refine (eq_prod_roots_of_monic_of_splits_id A.charpoly_monic
    (IsAlgClosed.splits A.charpoly)).trans ?_
  rw [split, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, C_0, sub_zero, Polynomial.count_roots]
  rfl

theorem factor_spec (A : Matrix ι ι ℂ) :
    (factor A).Monic ∧ (factor A).roots = nonzeroRoots A ∧ ¬ (factor A).IsRoot 0 := by
  have hm : (factor A).Monic := monic_multisetProd_X_sub_C _
  have hr : (factor A).roots = nonzeroRoots A := roots_multiset_prod_X_sub_C _
  refine ⟨hm, hr, fun h => ?_⟩
  have hx := (Polynomial.mem_roots hm.ne_zero).mpr h
  rw [hr, nonzeroRoots] at hx
  exact (Multiset.mem_filter.mp hx).2 rfl

theorem empty_case [IsEmpty ι] (A : Matrix ι ι ℂ) :
    (∀ k : ℕ, (A ^ k).trace = 0) ∧ nonzeroRoots A = 0 := by
  have ht : ∀ k : ℕ, (A ^ k).trace = 0 := fun _ => Matrix.trace_eq_zero_of_isEmpty _
  refine ⟨ht, ?_⟩
  unfold nonzeroRoots
  refine (MatrixProbe.moments (B := 0) (A := A.charpoly.roots) ?_).trans ?_
  · intro k
    rw [← trace_pow, ht]
    simp
  · simp

theorem nilpotent_case (A : Matrix ι ι ℂ) (h : IsNilpotent A) :
    (∀ k : ℕ, 0 < k → (A ^ k).trace = 0) ∧ nonzeroRoots A = 0 := by
  have ht : ∀ k : ℕ, 0 < k → (A ^ k).trace = 0 :=
    fun _ hk => (Matrix.isNilpotent_trace_of_isNilpotent (h.pow_of_pos hk.ne')).eq_zero
  refine ⟨ht, (recover A (0 : Matrix (Fin 0) (Fin 0) ℂ) ?_).trans
    (empty_case _).2⟩
  intro k hk
  rw [ht k hk, Matrix.trace_eq_zero_of_isEmpty]

/-- Arbitrary zero padding, with no restriction on the original matrix. -/
theorem zero_block (A : Matrix ι ι ℂ) :
    nonzeroRoots (fromBlocks A 0 0 (0 : Matrix κ κ ℂ)) = nonzeroRoots A := by
  have h := (nilpotent_case (0 : Matrix κ κ ℂ) ⟨1, pow_one _⟩).2
  unfold nonzeroRoots at *
  rw [charpoly_fromBlocks_zero₂₁, Polynomial.roots_mul
    (mul_ne_zero A.charpoly_monic.ne_zero (Matrix.charpoly_monic _).ne_zero),
    Multiset.filter_add, h, add_zero]

/-- A unit Jordan block differs from the identity but has the same traces at every
power. Its characteristic polynomial has a double root. -/
theorem jordan_test :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    J ≠ 1 ∧ J.charpoly = (X - 1) ^ 2 ∧
      (∀ k : ℕ, (J ^ k).trace = 2) ∧ nonzeroRoots J = nonzeroRoots (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro J
  have cp : J.charpoly = (1 : Matrix (Fin 2) (Fin 2) ℂ).charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [J]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eq
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) eq
    simp [J] at h
  · rw [cp, Matrix.charpoly_one, Fintype.card_fin]
  · intro k
    rw [trace_pow, cp, ← trace_pow, one_pow, Matrix.trace_one, Fintype.card_fin]
    norm_num
  · unfold nonzeroRoots
    rw [cp]

/-- Even widths can identify different scalar phases. -/
theorem even_test :
    (∀ k : ℕ, ((-1 : Matrix (Fin 1) (Fin 1) ℂ) ^ (2 * k)).trace =
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) ^ (2 * k)).trace) ∧
    nonzeroRoots (-1 : Matrix (Fin 1) (Fin 1) ℂ) ≠
      nonzeroRoots (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  constructor
  · intro k
    simp [pow_mul]
  · intro eq
    have h := (trace_iff _ _).mpr eq 1 (by decide)
    norm_num [Matrix.trace_neg, Matrix.trace_one] at h

end P2A.TraceAssembly
