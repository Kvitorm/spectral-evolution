import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Matrix
import Mathlib.LinearAlgebra.Vandermonde

/-! Matrix infrastructure probes. Row index is the source.
The comparison assumes a supplied left eigenpair. -/

open Matrix Filter
open scoped Matrix.Norms.Operator Topology
namespace P2A.MatrixProbe

theorem rowGrowth {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal
      ((↑(Finset.univ.sup fun i => ∑ j, ‖(A ^ k) i j‖₊) : ℝ) ^ (1 / (k : ℝ))))
      atTop (𝓝 (spectralRadius ℂ A)) := by
  simpa only [Matrix.linfty_opNorm_def] using
    spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A

theorem strictLoss {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (u v : ι → ℝ) (r s : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (left : u ᵥ* A = r • u)
    (bound : ∀ i, (A *ᵥ v) i ≤ s * v i)
    (leak : ∃ i, (A *ᵥ v) i < s * v i) : r < s := by
  obtain ⟨i, hi⟩ := leak
  have hpos : 0 < u ⬝ᵥ v := by
    exact Finset.sum_pos (fun j _ => mul_pos (hu j) (hv j)) ⟨i, Finset.mem_univ i⟩
  have h : u ⬝ᵥ (A *ᵥ v) < u ⬝ᵥ (s • v) := by
    exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (bound j) (hu j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi (hu i)⟩
  rw [Matrix.dotProduct_mulVec, left, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at h
  exact lt_of_mul_lt_mul_right h hpos.le

theorem descendMonic (p q : Polynomial ℤ) (hp : p.Monic) :
    p.map (Int.castRingHom ℂ) ∣ q.map (Int.castRingHom ℂ) ↔ p ∣ q :=
  Polynomial.map_dvd_map (Int.castRingHom ℂ) Int.cast_injective hp

/-- A positive shift removes any constraint on the multiplicity at zero. -/
theorem nonzeroCounts {n : ℕ} (z : Fin n → ℂ) (hz : Function.Injective z)
    (a b : Fin n → ℕ)
    (hm : ∀ k : ℕ, (∑ i, (a i : ℂ) * z i ^ (k + 1)) =
                    ∑ i, (b i : ℂ) * z i ^ (k + 1)) :
    ∀ i, z i ≠ 0 → a i = b i := by
  let v : Fin n → ℂ := fun i => ((a i : ℂ) - b i) * z i
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz
    intro k
    simpa only [v, mul_assoc, ← pow_succ', sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero] using hm k.val
  intro i hi
  have h : ((a i : ℂ) - b i) * z i = 0 := congrFun hv i
  exact Nat.cast_injective (R := ℂ) (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hi))

theorem moments {A B : Multiset ℂ}
    (h : ∀ k : ℕ, (A.map fun z => z ^ (k+1)).sum =
                   (B.map fun z => z ^ (k+1)).sum) :
    A.filter (· ≠ 0) = B.filter (· ≠ 0) := by
  classical
  let S := A.toFinset ∪ B.toFinset
  let e := (Fintype.equivFin ↥S).symm
  let z := fun i => (e i).val
  have hz : Function.Injective z := Subtype.val_injective.comp e.injective
  have expand (D : Multiset ℂ) (hd : D.toFinset ⊆ S) (k : ℕ) :
      (D.map fun x => x ^ (k+1)).sum =
      ∑ i, (D.count (z i) : ℂ) * z i ^ (k+1) := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine (Finset.sum_subset hd ?_).trans ?_
    · intro x _ hx
      simp only [Multiset.mem_toFinset] at hx
      simp [Multiset.count_eq_zero_of_notMem hx]
    · rw [← Finset.sum_attach]
      exact (e.sum_comp (fun x => (D.count x.val : ℂ) * x.val ^ (k+1))).symm
  have heq := nonzeroCounts z hz (fun i => A.count (z i)) (fun i => B.count (z i))
    (fun k => (expand A Finset.subset_union_left k).symm.trans
      ((h k).trans (expand B Finset.subset_union_right k)))
  apply Multiset.ext.mpr
  intro x
  rw [Multiset.count_filter, Multiset.count_filter]
  by_cases hx : x = 0
  · simp [hx]
  simp only [if_pos hx]
  by_cases hS : x ∈ S
  · obtain ⟨i, hi⟩ := e.surjective ⟨x, hS⟩
    have hzi : z i = x := congrArg Subtype.val hi
    simpa only [hzi] using heq i (hzi ▸ hx)
  · simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at hS
    rw [Multiset.count_eq_zero_of_notMem hS.1, Multiset.count_eq_zero_of_notMem hS.2]

open scoped NNReal

theorem countGrowth {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℕ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal
      ((↑(Finset.univ.sup fun i => ∑ j, ((A ^ k) i j : ℝ≥0)) : ℝ) ^ (1 / (k : ℝ))))
      atTop (𝓝 (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix A))) := by
  have he (k : ℕ) (i j : ι) :
      ‖(((Nat.castRingHom ℂ).mapMatrix A) ^ k) i j‖₊ = ((A ^ k) i j : ℝ≥0) := by
    rw [← map_pow]
    exact Complex.nnnorm_natCast _
  simpa only [he] using rowGrowth ((Nat.castRingHom ℂ).mapMatrix A)

open Polynomial

/-- The monic factors remaining after zero removal are unique. -/
theorem stripped (p q : Polynomial ℂ) (hp : p.Monic) (hq : q.Monic)
    (p0 : ¬ p.IsRoot 0) (q0 : ¬ q.IsRoot 0)
    (h : ∀ k : ℕ, (p.roots.map fun z => z ^ (k+1)).sum =
                   (q.roots.map fun z => z ^ (k+1)).sum) : p = q := by
  have keep (r : Polynomial ℂ) (h0 : ¬ r.IsRoot 0) :
      r.roots.filter (· ≠ 0) = r.roots := by
    exact Multiset.filter_eq_self.mpr fun x hx he =>
      h0 (he ▸ Polynomial.isRoot_of_mem_roots hx)
  have hr := moments h
  rw [keep p p0, keep q q0] at hr
  calc
    p = (p.roots.map fun a => X - C a).prod :=
      eq_prod_roots_of_monic_of_splits_id hp (IsAlgClosed.splits p)
    _ = (q.roots.map fun a => X - C a).prod := by rw [hr]
    _ = q := (eq_prod_roots_of_monic_of_splits_id hq (IsAlgClosed.splits q)).symm

/-- Remove one phase by taking a shifted difference. No periodicity is assumed. -/
theorem separate (S : Finset ℂ) (c : ℂ → ℂ)
    (unit : ∀ z ∈ S, ‖z‖ = 1)
    (lim : Tendsto (fun n : ℕ => ∑ z ∈ S, c z * z ^ n) atTop (𝓝 0)) :
    ∀ z ∈ S, c z = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert x S hx ih =>
    have rest : ∀ z ∈ S, c z = 0 := by
      let d := fun z => c z * (z - x)
      have hd : Tendsto (fun n : ℕ => ∑ z ∈ S, d z * z ^ n) atTop (𝓝 0) := by
        have h := (lim.comp (tendsto_add_atTop_nat 1)).sub (lim.const_mul x)
        rw [mul_zero, sub_zero] at h
        refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
        simp only [Function.comp_apply, Finset.sum_insert hx, mul_add, Finset.mul_sum]
        rw [show c x * x ^ (n + 1) = x * (c x * x ^ n) by ring, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by dsimp [d]; ring
      intro z hz
      have h := ih d (fun y hy => unit y (Finset.mem_insert_of_mem hy)) hd z hz
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (by
        intro hzx
        exact hx (hzx ▸ hz)))
    have one : Tendsto (fun n : ℕ => c x * x ^ n) atTop (𝓝 0) := by
      refine lim.congr' (Filter.Eventually.of_forall fun n => ?_)
      rw [Finset.sum_insert hx, Finset.sum_eq_zero (fun z hz => by rw [rest z hz, zero_mul]),
        add_zero]
    have hnorm : Tendsto (fun _ : ℕ => ‖c x‖) atTop (𝓝 0) := by
      simpa only [norm_mul, norm_pow, unit x (Finset.mem_insert_self _ _), one_pow,
        mul_one, norm_zero] using one.norm
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm)
    · exact rest z hz

end P2A.MatrixProbe
