import P2A.LiftRadius
import P2A.IntegerFactor

/-! Integer characteristic factors under finite outgoing graph lifts. -/

open Matrix Polynomial P2A.Core

namespace P2A.LiftFactor

section LinearAlgebra

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- An invariant first summand supplies the first diagonal block. The second
summand need not be invariant. -/
theorem charpoly_dvd_prod (f : Module.End K U) (T : Module.End K (U × V))
    (h : ∀ x, T (x, 0) = (f x, 0)) :
    f.charpoly ∣ T.charpoly := by
  classical
  let b := Module.Free.chooseBasis K U
  let c := Module.Free.chooseBasis K V
  let A := LinearMap.toMatrix (b.prod c) (b.prod c) T
  have block : A = Matrix.fromBlocks (LinearMap.toMatrix b b f) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    ext (i | i) (j | j)
    · simp [A, LinearMap.toMatrix, h]
    · rfl
    · simp [A, LinearMap.toMatrix, h]
    · rfl
  rw [← LinearMap.charpoly_toMatrix T (b.prod c)]
  change f.charpoly ∣ A.charpoly
  rw [block, Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix]
  exact dvd_mul_right _ _

/-- An injective intertwiner identifies the first space with an invariant
subspace of the second, preserving the full characteristic polynomial there. -/
theorem charpoly_dvd_of_intertwine (f : Module.End K U) (g : Module.End K V)
    (i : U →ₗ[K] V) (hi : Function.Injective i) (h : ∀ x, g (i x) = i (f x)) :
    f.charpoly ∣ g.charpoly := by
  obtain ⟨Q, hQ⟩ := (LinearMap.range i).exists_isCompl
  let e : (U × Q) ≃ₗ[K] V :=
    ((LinearEquiv.ofInjective i hi).prodCongr (LinearEquiv.refl K Q)).trans
      (Submodule.prodEquivOfIsCompl _ Q hQ)
  have he (x : U) : e (x, 0) = i x := by
    change i x + 0 = i x
    exact add_zero _
  rw [← e.symm.charpoly_conj g]
  apply charpoly_dvd_prod f
  intro x
  change e.symm (g (e (x, 0))) = (f x, 0)
  rw [LinearEquiv.symm_apply_eq, he, he, h]

end LinearAlgebra

section Factors

/-- Delete powers of the variable without assuming that the matrices are nonsingular. -/
theorem factor_dvd_of_charpolyZ_dvd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℕ) (B : Matrix κ κ ℕ)
    (h : IntegerFactor.charpolyZ A ∣ IntegerFactor.charpolyZ B) :
    IntegerFactor.factor A ∣ IntegerFactor.factor B := by
  have hx : ¬ X ∣ IntegerFactor.factor A := by
    intro hX
    apply (IntegerFactor.factor_spec A).2.1
    apply Polynomial.dvd_iff_isRoot.mp
    simpa only [C_0, sub_zero] using hX
  have strip (n : ℕ) (hd : IntegerFactor.factor A ∣ X ^ n * IntegerFactor.factor B) :
      IntegerFactor.factor A ∣ IntegerFactor.factor B := by
    induction n with
    | zero => simpa using hd
    | succ n ih =>
      rw [pow_succ', mul_assoc] at hd
      exact ih ((prime_X.left_dvd_or_dvd_right_of_dvd_mul hd).resolve_left hx)
  rw [IntegerFactor.charpoly_split A, IntegerFactor.charpoly_split B] at h
  exact strip _ (dvd_trans (dvd_mul_left _ _) h)

end Factors

section Lift

variable {V E W D : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype D]
    {G : Graph V E} {B : Graph W D}

/-- Pull a column back along the vertex map. -/
def pull (L : G.Lift B) (R : Type*) [Semiring R] : (W → R) →ₗ[R] (V → R) :=
  LinearMap.funLeft R R L.vertex

theorem pull_injective (L : G.Lift B) (R : Type*) [Semiring R] :
    Function.Injective (pull L R) := by
  intro a b h
  funext w
  obtain ⟨v, rfl⟩ := L.onto w
  exact congrFun h v

variable [DecidableEq V] [DecidableEq W]

theorem intertwine (L : G.Lift B) {R : Type*} [CommSemiring R] (f : W → R) :
    ((Nat.castRingHom R).mapMatrix G.adj).mulVecLin (pull L R f) =
      pull L R (((Nat.castRingHom R).mapMatrix B.adj).mulVecLin f) :=
  LiftRadius.pull_cast L f

theorem invariant (L : G.Lift B) {R : Type*} [CommSemiring R] {x : V → R}
    (hx : x ∈ LinearMap.range (pull L R)) :
    ((Nat.castRingHom R).mapMatrix G.adj).mulVecLin x ∈ LinearMap.range (pull L R) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨_, (intertwine L f).symm⟩

/-- Divisibility over the integers, including the multiplicity at zero.
Monicity allows descent from the invariant subspace calculation over ℂ. -/
theorem charpolyZ_dvd (L : G.Lift B) :
    IntegerFactor.charpolyZ B.adj ∣ IntegerFactor.charpolyZ G.adj := by
  have hm : (IntegerFactor.charpolyZ B.adj).Monic := Matrix.charpoly_monic _
  apply (Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective hm).mp
  rw [IntegerFactor.map_charpolyZ, IntegerFactor.map_charpolyZ,
    ← Matrix.charpoly_mulVecLin, ← Matrix.charpoly_mulVecLin]
  exact charpoly_dvd_of_intertwine _ _ (pull L ℂ) (pull_injective L ℂ) (intertwine L)

/-- The nonzero characteristic factor of the base divides that of the lift in ℤ[X]. -/
theorem factor_dvd (L : G.Lift B) :
    IntegerFactor.factor B.adj ∣ IntegerFactor.factor G.adj :=
  factor_dvd_of_charpolyZ_dvd B.adj G.adj (charpolyZ_dvd L)

end Lift

end P2A.LiftFactor
