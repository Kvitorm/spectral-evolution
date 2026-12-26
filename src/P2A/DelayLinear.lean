import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Data.Complex.Basic

/-! A delayed intertwiner is an isomorphism on every shifted kernel away from zero. -/

open Module LinearMap

noncomputable section
namespace P2A.DelayLinear

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem intertwine_pow {Q : End ℂ V} {K : End ℂ W} {P : W →ₗ[ℂ] V}
    (h : Q.comp P = P.comp K) (d : ℕ) (x : W) :
    (Q ^ d) (P x) = P ((K ^ d) x) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
    exact DFunLike.congr_fun h _

theorem intertwine_shift {Q : End ℂ V} {K : End ℂ W} {P : W →ₗ[ℂ] V}
    (h : Q.comp P = P.comp K) (z : ℂ) (m : ℕ) (x : W) :
    ((Q - z • 1) ^ m) (P x) = P (((K - z • 1) ^ m) x) := by
  apply intertwine_pow _ m x
  ext y
  have he : Q (P y) = P (K y) := DFunLike.congr_fun h y
  simp [he]

/-- A vector killed by an unshifted power cannot lie in a nonzero primary space
unless it vanishes. -/
theorem zero_of_killed (T : End ℂ V) {z : ℂ} (hz : z ≠ 0) (m d : ℕ) {x : V}
    (hx : x ∈ ker ((T - z • 1) ^ m)) (hd : (T ^ d) x = 0) : x = 0 := by
  have h := T.disjoint_genEigenspace hz m d
  rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat, zero_smul, sub_zero] at h
  exact Submodule.disjoint_def.mp h x hx (mem_ker.mpr hd)

theorem pow_preserves (T : End ℂ V) (z : ℂ) (m d : ℕ) :
    ∀ x ∈ ker ((T - z • 1) ^ m), (T ^ d) x ∈ ker ((T - z • 1) ^ m) := by
  rw [← Module.End.genEigenspace_nat]
  intro x hx
  exact Module.End.mapsTo_genEigenspace_of_comm ((Commute.refl T).pow_right d) z m hx

theorem preimage_pow [FiniteDimensional ℂ V] (T : End ℂ V) {z : ℂ} (hz : z ≠ 0)
    (m d : ℕ) {y : V} (hy : y ∈ ker ((T - z • 1) ^ m)) :
    ∃ x ∈ ker ((T - z • 1) ^ m), (T ^ d) x = y := by
  let S := ker ((T - z • 1) ^ m)
  let f : S →ₗ[ℂ] S := (T ^ d).restrict (pow_preserves T z m d)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (zero_of_killed T hz m d x.property (congrArg Subtype.val hx))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi ⟨y, hy⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- The actual restriction of the intertwiner to the two shifted kernels. -/
def kernelMap (Q : End ℂ V) (K : End ℂ W) (P : W →ₗ[ℂ] V)
    (h : Q.comp P = P.comp K) (z : ℂ) (m : ℕ) :
    ker ((K - z • 1) ^ m) →ₗ[ℂ] ker ((Q - z • 1) ^ m) :=
  P.restrict (by
    intro x hx
    rw [mem_ker, intertwine_shift h, mem_ker.mp hx, map_zero])

theorem kernelMap_injective (Q : End ℂ V) (K : End ℂ W) (P : W →ₗ[ℂ] V)
    (h : Q.comp P = P.comp K) (d : ℕ) (hk : ker P ≤ ker (K ^ d))
    {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    Function.Injective (kernelMap Q K P h z m) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hp : P x = 0 := congrArg Subtype.val hx
  exact Subtype.ext (zero_of_killed K hz m d x.property (mem_ker.mp (hk (mem_ker.mpr hp))))

/-- Lift after two inverse steps inside the target kernel. Only the target
requires finite dimension. -/
theorem kernelMap_surjective [FiniteDimensional ℂ V]
    (Q : End ℂ V) (K : End ℂ W) (P : W →ₗ[ℂ] V) (h : Q.comp P = P.comp K)
    (d : ℕ) (hk : ker P ≤ ker (K ^ d)) (hr : range (Q ^ d) ≤ range P)
    {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    Function.Surjective (kernelMap Q K P h z m) := by
  intro y
  obtain ⟨u, hu, huy⟩ := preimage_pow Q hz m d y.property
  obtain ⟨v, _, hvu⟩ := preimage_pow Q hz m d hu
  obtain ⟨w, hw⟩ := hr (show u ∈ range (Q ^ d) from ⟨v, hvu⟩)
  have herr : ((K - z • 1) ^ m) w ∈ ker P := by
    rw [mem_ker, ← intertwine_shift h, hw]
    exact mem_ker.mp hu
  have hw' : (K ^ d) w ∈ ker ((K - z • 1) ^ m) := by
    have hc : K.comp (K ^ d) = (K ^ d).comp K := (Commute.refl K).pow_right d |>.eq
    rw [mem_ker, intertwine_shift hc]
    exact mem_ker.mp (hk herr)
  refine ⟨⟨(K ^ d) w, hw'⟩, Subtype.ext ?_⟩
  change P ((K ^ d) w) = y.val
  rw [← intertwine_pow h, hw, huy]

section Comparison

variable [FiniteDimensional ℂ V]
  (Q : End ℂ V) (K : End ℂ W) (P : W →ₗ[ℂ] V) (h : Q.comp P = P.comp K)
  (d : ℕ) (hk : ker P ≤ ker (K ^ d)) (hr : range (Q ^ d) ≤ range P)
  {z : ℂ} (hz : z ≠ 0)

include hk hr hz in
/-- For every exponent, the original map restricts to a bijection. -/
theorem kernelMap_bijective (m : ℕ) : Function.Bijective (kernelMap Q K P h z m) :=
  ⟨kernelMap_injective Q K P h d hk hz m, kernelMap_surjective Q K P h d hk hr hz m⟩

/-- A linear equivalence with forward map given by P. -/
def kernelEquiv (m : ℕ) : ker ((K - z • 1) ^ m) ≃ₗ[ℂ] ker ((Q - z • 1) ^ m) :=
  LinearEquiv.ofBijective (kernelMap Q K P h z m)
    (kernelMap_bijective Q K P h d hk hr hz m)

theorem kernelEquiv_apply (m : ℕ) (x : ker ((K - z • 1) ^ m)) :
    (kernelEquiv Q K P h d hk hr hz m x : V) = P x := rfl

include h hk hr hz in
/-- Equality of the whole nullity sequence, including exponent zero. -/
theorem finrank_ker_eq (m : ℕ) :
    finrank ℂ (ker ((K - z • 1) ^ m)) = finrank ℂ (ker ((Q - z • 1) ^ m)) :=
  (kernelEquiv Q K P h d hk hr hz m).finrank_eq

/-- Restriction of the endomorphism to the full primary space. -/
def primaryEnd (T : End ℂ W) (a : ℂ) : End ℂ (T.maxGenEigenspace a) :=
  T.restrict (fun _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl T) a hx)

/-- The restrictions to finite kernels assemble to the same map on their union. -/
def primaryMap (S : End ℂ V) (T : End ℂ W) (F : W →ₗ[ℂ] V)
    (hc : S.comp F = F.comp T) (a : ℂ) :
    T.maxGenEigenspace a →ₗ[ℂ] S.maxGenEigenspace a :=
  F.restrict (by
    intro x hx
    obtain ⟨m, hm⟩ := (T.mem_maxGenEigenspace a x).mp hx
    exact (S.mem_maxGenEigenspace a _).mpr
      ⟨m, by rw [intertwine_shift hc, hm, map_zero]⟩)

include hk hr hz in
theorem primaryMap_bijective : Function.Bijective (primaryMap Q K P h z) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨m, hm⟩ := (K.mem_maxGenEigenspace z _).mp x.property
    have hp : P x = 0 := congrArg Subtype.val hx
    exact Subtype.ext (zero_of_killed K hz m d (mem_ker.mpr hm) (mem_ker.mp (hk (mem_ker.mpr hp))))
  · intro y
    obtain ⟨m, hm⟩ := (Q.mem_maxGenEigenspace z _).mp y.property
    obtain ⟨x, hx⟩ := kernelMap_surjective Q K P h d hk hr hz m ⟨y.val, mem_ker.mpr hm⟩
    have he : P x.val = y.val := congrArg Subtype.val hx
    exact ⟨⟨x.val, (K.mem_maxGenEigenspace z _).mpr ⟨m, mem_ker.mp x.property⟩⟩,
      Subtype.ext he⟩

def primaryEquiv : K.maxGenEigenspace z ≃ₗ[ℂ] Q.maxGenEigenspace z :=
  LinearEquiv.ofBijective (primaryMap Q K P h z) (primaryMap_bijective Q K P h d hk hr hz)

theorem primaryEquiv_apply (x : K.maxGenEigenspace z) :
    (primaryEquiv Q K P h d hk hr hz x : V) = P x := rfl

/-- Similarity on the entire primary space, including the nilpotent part. -/
theorem primary_intertwine (x : K.maxGenEigenspace z) :
    primaryEquiv Q K P h d hk hr hz (primaryEnd K z x) =
      primaryEnd Q z (primaryEquiv Q K P h d hk hr hz x) := by
  apply Subtype.ext
  exact (DFunLike.congr_fun h x.val).symm

end Comparison

end P2A.DelayLinear
