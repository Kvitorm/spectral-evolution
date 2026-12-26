import P2A.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Finite transfer of centered fiber statistics. The hypotheses in the width
estimates are bin bounds. All test functions are fixed before varying width.
-/

namespace P2A.BinTransfer
open P2A.Core P2A.Core.Fib Finset Filter Asymptotics
open scoped Classical

universe u

section Finite
variable {X : Type u} [Fintype X] [DecidableEq X] (g : X → X)

/-- The cutoff includes the centering point even if no fiber has size one.
The zero term counts outputs outside the image. -/
theorem expand (t : Depth) (φ : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (bound : ∀ y, size g t y ≤ M) :
    centered g t φ = ∑ a ∈ range (M + 1), φ a * centeredBin g t a := by
  simp only [centeredBin, centered, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : size g t y ∈ range (M + 1) := mem_range.mpr (Nat.lt_succ_of_le (bound y))
  have h1 : 1 ∈ range (M + 1) := mem_range.mpr (Nat.lt_succ_of_le hM)
  simp [mul_sub, mul_ite, sum_sub_distrib, hy, h1]

/-- Only depths one and r enter this identity. A bound through T supplies both. -/
theorem expand_error (φ : ℕ → ℝ) (M T : ℕ) (hM : 1 ≤ M)
    (bound : ∀ j : ℕ, 1 ≤ j → j ≤ T → ∀ y, size g ⟨j⟩ y ≤ M)
    (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ T) :
    centered g ⟨r⟩ φ - (r : ℝ) * centered g ⟨1⟩ φ =
      ∑ a ∈ range (M + 1), φ a * (centeredBin g ⟨r⟩ a - (r : ℝ) * centeredBin g ⟨1⟩ a) := by
  rw [expand g ⟨r⟩ φ M hM (bound r hr ht),
    expand g ⟨1⟩ φ M hM (bound 1 le_rfl (hr.trans ht)),
    Finset.mul_sum, ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- A fiber at depth j+1 is covered by fibers at j over one-step preimages. -/
theorem iterate_cap {m : ℕ} (cap : hasCap g m) (j : ℕ) (y : X) :
    size g ⟨j⟩ y ≤ m ^ j := by
  induction j generalizing y with
  | zero =>
    simp [size]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  | succ j ih =>
    let S := univ.filter fun z => g z = y
    let F (z : X) := univ.filter fun x => g^[j] x = z
    have hs : S.card ≤ m := by simpa [S, size] using cap.2 y
    have sub : (univ.filter fun x => g^[j.succ] x = y) ⊆ S.biUnion F := by
      intro x hx
      have h := (mem_filter.mp hx).2
      rw [Function.iterate_succ_apply'] at h
      exact mem_biUnion.mpr ⟨g^[j] x, mem_filter.mpr ⟨mem_univ _, h⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    calc
      size g ⟨j.succ⟩ y ≤ (S.biUnion F).card := card_le_card sub
      _ ≤ ∑ z ∈ S, (F z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ S, m ^ j := sum_le_sum fun z _ => ih z
      _ = S.card * m ^ j := by rw [sum_const, smul_eq_mul]
      _ ≤ m * m ^ j := Nat.mul_le_mul_right _ hs
      _ = m ^ j.succ := (pow_succ' m j).symm

/-- A single support bound for every depth up to T, including time zero. -/
theorem horizon_cap {m : ℕ} (cap : hasCap g m) (T : ℕ) :
    1 ≤ m ^ T ∧ ∀ j : ℕ, j ≤ T → ∀ y, size g ⟨j⟩ y ≤ m ^ T := by
  have hm : 1 ≤ m := le_trans (by decide : 1 ≤ 2) cap.1
  exact ⟨one_le_pow₀ hm, fun j hj y =>
    (iterate_cap g cap j y).trans (pow_le_pow_right₀ hm hj)⟩

/-- Outside the support neither the raw count nor its centering point contributes. -/
theorem above_cap {m : ℕ} (cap : hasCap g m) {T j a : ℕ}
    (hj : j ≤ T) (ha : m ^ T < a) : centeredBin g ⟨j⟩ a = 0 := by
  obtain ⟨h1, bound⟩ := horizon_cap g cap T
  unfold centeredBin centered
  apply sum_eq_zero
  intro y _
  simp only [if_neg ((bound j hj y).trans_lt ha).ne, if_neg (h1.trans_lt ha).ne, sub_zero]

end Finite

section Widths
variable {X : ℕ → Type u} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (g : ∀ n, X n → X n)

/-- The test function is fixed across widths. Subtraction takes place in ℝ. -/
noncomputable def statError (r : ℕ) (φ : ℕ → ℝ) (n : ℕ) : ℝ :=
  centered (g n) ⟨r⟩ φ - (r : ℝ) * centered (g n) ⟨1⟩ φ

/-- The centered count error for one fiber size. -/
noncomputable def binError (r a n : ℕ) : ℝ :=
  centeredBin (g n) ⟨r⟩ a - (r : ℝ) * centeredBin (g n) ⟨1⟩ a

/-- Transfer the common bin estimate with no change of threshold or rate.
Only the coefficient depends on the chosen statistic. -/
theorem stat_bound {m T : ℕ} (cap : ∀ n, hasCap (g n) m) {θ K : ℝ} {N : ℕ}
    (bins : ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, a ≤ m ^ T →
      ∀ n ≥ N, |binError g r a n| ≤ K * θ ^ n)
    (φ : ℕ → ℝ) (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ T) (n : ℕ) (hn : N ≤ n) :
    |statError g r φ n| ≤ ((∑ a ∈ range (m ^ T + 1), |φ a|) * K) * θ ^ n := by
  obtain ⟨hM, b⟩ := horizon_cap (g n) (cap n) T
  unfold statError
  rw [expand_error (g n) φ (m ^ T) T hM (fun j _ hj => b j hj) r hr ht]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  apply sum_le_sum
  intro a ha
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bins r hr ht a (Nat.le_of_lt_succ (mem_range.mp ha)) n hn)
    (abs_nonneg _)

end Widths

/-- Finitely many separate big-O estimates admit one rate, coefficient and
starting width. The empty family still gets a positive rate below ρ. -/
theorem uniform_rates {ι : Type u} (s : Finset ι) (E : ι → ℕ → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ)
    (each : ∀ i ∈ s, ∃ b : ℝ, 0 < b ∧ b < ρ ∧ E i =O[atTop] (fun n : ℕ => b ^ n)) :
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < ρ ∧ 0 ≤ K ∧
      ∀ i ∈ s, ∀ n ≥ N, |E i n| ≤ K * θ ^ n := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨θ, hθ, lt⟩ := exists_between hρ
    exact ⟨θ, 0, 0, hθ, lt, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨θ, K, N, hθ, lt, hK, old⟩ := ih (fun j hj => each j (mem_insert_of_mem hj))
    obtain ⟨b, hb, blt, big⟩ := each i (mem_insert_self i s)
    obtain ⟨L, ev⟩ := big.bound
    obtain ⟨M, new⟩ := eventually_atTop.mp ev
    have nonneg : 0 ≤ max K L := hK.trans (le_max_left _ _)
    refine ⟨max θ b, max K L, max N M, hθ.trans_le (le_max_left _ _),
      max_lt lt blt, nonneg, ?_⟩
    intro j hj n hn
    rcases mem_insert.mp hj with rfl | hm
    · have e := new n ((le_max_right _ _).trans hn)
      simp only [Real.norm_eq_abs, abs_of_pos (pow_pos hb n)] at e
      exact e.trans (mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hb.le
        (le_max_right _ _) n) (pow_nonneg hb.le n) nonneg)
    · exact (old j hm n ((le_max_left _ _).trans hn)).trans
        (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hθ.le
          (le_max_left _ _) n) (pow_nonneg hθ.le n) nonneg)

section Family
variable {X : ℕ → Type u} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (g : ∀ n, X n → X n)

/-- Choose witnesses before the test function. Only the finite sum in the
coefficient varies with φ. The rate and starting width work for all depths. -/
theorem transfer {m : ℕ} (cap : ∀ n, hasCap (g n) m) (T : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (each : ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, a ≤ m ^ T →
      ∃ b : ℝ, 0 < b ∧ b < ρ ∧ binError g r a =O[atTop] (fun n : ℕ => b ^ n)) :
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < ρ ∧ 0 ≤ K ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, a ≤ m ^ T →
        ∀ n ≥ N, |binError g r a n| ≤ K * θ ^ n) ∧
      ∀ φ : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r → r ≤ T →
        (∀ n ≥ N, |statError g r φ n| ≤ ((∑ a ∈ range (m ^ T + 1), |φ a|) * K) * θ ^ n) ∧
        statError g r φ =O[atTop] (fun n : ℕ => θ ^ n) := by
  let s := (range T).biUnion fun j => (range (m ^ T + 1)).image fun a => (j + 1, a)
  let E := fun i : ℕ × ℕ => binError g i.1 i.2
  have small : ∀ i ∈ s, ∃ b : ℝ, 0 < b ∧ b < ρ ∧ E i =O[atTop] (fun n : ℕ => b ^ n) := by
    intro i hi
    obtain ⟨j, hj, hab⟩ := mem_biUnion.mp hi
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hab
    exact each (j + 1) (Nat.succ_pos _) (mem_range.mp hj) a (Nat.le_of_lt_succ (mem_range.mp ha))
  obtain ⟨θ, K, N, hθ, lt, hK, all⟩ := uniform_rates s E ρ hρ small
  have bins : ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, a ≤ m ^ T →
      ∀ n ≥ N, |binError g r a n| ≤ K * θ ^ n := by
    intro r hr ht a ha
    apply all (r, a)
    exact mem_biUnion.mpr ⟨r - 1, mem_range.mpr (by omega),
      mem_image.mpr ⟨a, mem_range.mpr (by omega), Prod.ext (by dsimp; omega) rfl⟩⟩
  refine ⟨θ, K, N, hθ, lt, hK, bins, ?_⟩
  intro φ r hr ht
  have u := stat_bound g cap bins φ r hr ht
  refine ⟨u, IsBigO.of_bound ((∑ a ∈ range (m ^ T + 1), |φ a|) * K) ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hθ n)] using u n hn

end Family

section Losses
variable {X : Type u} [Fintype X] [DecidableEq X] (g : X → X)

/-- The zero bin counts missed outputs. -/
theorem as_deficit (t : Depth) :
    centered g t (fun a => if a = 0 then 1 else 0) = (deficit g t : ℝ) := by
  simp [centered, deficit, bin]

/-- The ordered-pair test vanishes at one and counts both orders. -/
theorem as_collisions (t : Depth) :
    centered g t (fun a => ((a * (a - 1) : ℕ) : ℝ)) = (collisions g t : ℝ) := by
  simp [centered, collisions]

end Losses

section Converse
variable {X : ℕ → Type u} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (g : ∀ n, X n → X n)

/-- The same smaller base works for deficits and ordered collisions. -/
theorem loss_bounds {m : ℕ} (cap : ∀ n, hasCap (g n) m) (T : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (each : ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, a ≤ m ^ T →
      ∃ b : ℝ, 0 < b ∧ b < ρ ∧ binError g r a =O[atTop] (fun n : ℕ => b ^ n)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ ∀ r : ℕ, 1 ≤ r → r ≤ T →
      ((fun n => (deficit (g n) ⟨r⟩ : ℝ) - (r : ℝ) * (deficit (g n) ⟨1⟩ : ℝ))
        =O[atTop] (fun n : ℕ => θ ^ n)) ∧
      (fun n => (collisions (g n) ⟨r⟩ : ℝ) - (r : ℝ) * (collisions (g n) ⟨1⟩ : ℝ))
        =O[atTop] (fun n : ℕ => θ ^ n) := by
  obtain ⟨θ, _, _, h, lt, _, _, stats⟩ := transfer g cap T ρ hρ each
  refine ⟨θ, h, lt, fun r hr ht => ⟨?_, ?_⟩⟩
  · simpa only [← as_deficit] using
      (stats (fun a => if a = 0 then 1 else 0) r hr ht).2
  · simpa only [← as_collisions] using
      (stats (fun a => ((a * (a - 1) : ℕ) : ℝ)) r hr ht).2

/-- An indicator test recovers any requested centered bin, including one. -/
theorem indicator_test (T : ℕ) (ρ : ℝ)
    (all : ∀ φ : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r → r ≤ T →
      ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ statError g r φ =O[atTop] (fun n : ℕ => θ ^ n))
    (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ T) (a : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ binError g r a =O[atTop] (fun n : ℕ => θ ^ n) :=
  all (fun j => if j = a then 1 else 0) r hr ht

/-- Under a common cap, estimates for all centered bins and all fixed tests
are equivalent. Neither side assumes a common coefficient across tests. -/
theorem bins_iff_stats {m : ℕ} (cap : ∀ n, hasCap (g n) m) (T : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ,
      ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ binError g r a =O[atTop] (fun n : ℕ => θ ^ n)) ↔
    (∀ φ : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r → r ≤ T →
      ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ statError g r φ =O[atTop] (fun n : ℕ => θ ^ n)) := by
  constructor
  · intro bins
    obtain ⟨θ, _, _, h, lt, _, _, stats⟩ :=
      transfer g cap T ρ hρ (fun r hr ht a _ => bins r hr ht a)
    exact fun φ r hr ht => ⟨θ, h, lt, (stats φ r hr ht).2⟩
  · exact indicator_test g T ρ

end Converse
end P2A.BinTransfer
