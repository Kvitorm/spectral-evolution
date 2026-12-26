import P2A.TraceAssembly

/-! Integer characteristic factors of finite natural matrices.
Only traces of positive powers enter the comparison and product laws. -/

open Matrix Polynomial

namespace P2A.IntegerFactor

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Take the characteristic polynomial after entrywise inclusion in ℤ. -/
noncomputable def charpolyZ (A : Matrix ι ι ℕ) : ℤ[X] :=
  ((Nat.castRingHom ℤ).mapMatrix A).charpoly

/-- Divide by exactly the power of X belonging to the zero root. -/
noncomputable def factor (A : Matrix ι ι ℕ) : ℤ[X] :=
  charpolyZ A /ₘ X ^ (charpolyZ A).rootMultiplicity 0

theorem charpoly_split (A : Matrix ι ι ℕ) :
    charpolyZ A = X ^ (charpolyZ A).rootMultiplicity 0 * factor A := by
  simpa only [factor, C_0, sub_zero] using
    (pow_mul_divByMonic_rootMultiplicity_eq (charpolyZ A) 0).symm

theorem maximal (A : Matrix ι ι ℕ) :
    ¬ X ^ ((charpolyZ A).rootMultiplicity 0 + 1) ∣ charpolyZ A := by
  have h : charpolyZ A ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  simpa only [C_0, sub_zero] using pow_rootMultiplicity_not_dvd h 0

theorem map_charpolyZ (A : Matrix ι ι ℕ) :
    (charpolyZ A).map (Int.castRingHom ℂ) = ((Nat.castRingHom ℂ).mapMatrix A).charpoly := by
  rw [charpolyZ, ← Matrix.charpoly_map]
  congr 1

theorem map_factor (A : Matrix ι ι ℕ) :
    (factor A).map (Int.castRingHom ℂ) =
      TraceAssembly.factor ((Nat.castRingHom ℂ).mapMatrix A) := by
  have h := eq_rootMultiplicity_map (p := charpolyZ A) (f := Int.castRingHom ℂ)
    Int.cast_injective 0
  rw [map_charpolyZ, _root_.map_zero] at h
  rw [factor, map_divByMonic _ (monic_X_pow _), Polynomial.map_pow, map_X,
    h, map_charpolyZ]
  let B := (Nat.castRingHom ℂ).mapMatrix A
  exact (congrArg (fun p : ℂ[X] => p /ₘ X ^ B.charpoly.rootMultiplicity 0)
    (TraceAssembly.charpoly_split B)).trans
    (mul_divByMonic_cancel_left _ (monic_X_pow _))

theorem factor_spec (A : Matrix ι ι ℕ) :
    (factor A).Monic ∧ ¬ (factor A).IsRoot 0 ∧
    ((factor A).map (Int.castRingHom ℂ)).roots =
      TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix A) := by
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h := TraceAssembly.factor_spec ((Nat.castRingHom ℂ).mapMatrix A)
  rw [hi.monic_map_iff, map_factor]
  refine ⟨h.1, ?_, h.2.1⟩
  have hn : charpolyZ A ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  simpa only [IsRoot, factor, C_0, sub_zero] using
    eval_divByMonic_pow_rootMultiplicity_ne_zero 0 hn

theorem trace_cast (A : Matrix ι ι ℕ) (n : ℕ) :
    (((Nat.castRingHom ℂ).mapMatrix A) ^ n).trace = ((A ^ n).trace : ℂ) := by
  rw [← _root_.map_pow]
  exact (AddMonoidHom.map_trace (Nat.castRingHom ℂ) (A ^ n)).symm

/-- Comparison does not require matching matrix sizes. -/
theorem factor_eq (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ)
    (h : ∀ n : ℕ, 0 < n → (A ^ n).trace = (B ^ n).trace) :
    factor A = factor B := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_factor, map_factor]
  apply TraceAssembly.factor_eq
  intro n hn
  rw [trace_cast, trace_cast, h n hn]

/-- Equality retains every nonzero multiplicity and hence every positive trace. -/
theorem factor_eq_iff (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ) :
    factor A = factor B ↔ ∀ n : ℕ, 0 < n → (A ^ n).trace = (B ^ n).trace := by
  refine ⟨fun h n hn => ?_, factor_eq A B⟩
  have he := (TraceAssembly.trace_iff ((Nat.castRingHom ℂ).mapMatrix A)
    ((Nat.castRingHom ℂ).mapMatrix B)).mpr (by
      rw [← (factor_spec A).2.2, ← (factor_spec B).2.2, h]) n hn
  rw [trace_cast, trace_cast] at he
  exact_mod_cast he

/-- The sum of multisets retains repetitions shared between the summands. -/
theorem nonzeroRoots_add (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ) (D : Matrix μ μ ℕ)
    (h : ∀ n : ℕ, 0 < n → (A ^ n).trace = (B ^ n).trace + (D ^ n).trace) :
    TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix A) =
      TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix B) +
      TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix D) := by
  unfold TraceAssembly.nonzeroRoots
  rw [← Multiset.filter_add]
  apply MatrixProbe.moments
  intro k
  rw [Multiset.map_add, Multiset.sum_add, ← TraceAssembly.trace_pow,
    ← TraceAssembly.trace_pow, ← TraceAssembly.trace_pow, trace_cast, trace_cast,
    trace_cast, h _ (Nat.succ_pos k), Nat.cast_add]

/-- The additive decomposition of positive traces gives a product over ℤ. -/
theorem factor_mul (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ) (D : Matrix μ μ ℕ)
    (h : ∀ n : ℕ, 0 < n → (A ^ n).trace = (B ^ n).trace + (D ^ n).trace) :
    factor A = factor B * factor D := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Polynomial.map_mul, map_factor, map_factor, map_factor]
  unfold TraceAssembly.factor
  rw [nonzeroRoots_add A B D h, Multiset.map_add, Multiset.prod_add]

theorem factor_empty [IsEmpty ι] (A : Matrix ι ι ℕ) : factor A = 1 := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [map_factor, TraceAssembly.factor, (TraceAssembly.empty_case _).2]
  simp

/-- A conditional recurrence with dimensions allowed to vary at each depth.
The zeroth matrix may be indexed by the empty type. -/
theorem factor_prod {I J : ℕ → Type*}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (A : ∀ i, Matrix (I i) (I i) ℕ) (L : ∀ i, Matrix (J i) (J i) ℕ)
    (t : ℕ) (h0 : factor (A 0) = 1)
    (step : ∀ j, j < t → ∀ n : ℕ, 0 < n →
      (A (j + 1) ^ n).trace = (A j ^ n).trace + (L (j + 1) ^ n).trace) :
    factor (A t) = ∏ j ∈ Finset.range t, factor (L (j + 1)) := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    rw [Finset.prod_range_succ, factor_mul _ _ _ (step t (Nat.lt_succ_self t)),
      ih (fun j hj => step j (Nat.lt_succ_of_lt hj))]

end P2A.IntegerFactor
