import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Estimates for one group of intermediate points in a finite endomap. -/
namespace P2A.Defect

open Finset

noncomputable section

variable {X : Type*} (s : Finset X) (a : X → ℕ)

/-- Contribution of a group to a centered three-time increment. -/
def delta (f : ℕ → ℝ) : ℝ :=
  f (∑ x ∈ s, a x) - f s.card - ∑ x ∈ s, f (a x)

/-- Number of nonunit slots in a branching group. -/
def hits : ℕ := if 2 ≤ s.card then (s.filter fun x => a x ≠ 1).card else 0

private def occ (n : ℕ) : ℕ := if n = 0 then 0 else 1

private def pairs (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1)

/-- The signed contribution of a single output of multiplicity n. -/
def weight (M n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) - 2 * M * (if n = 0 then 1 else 0)

private theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  cases n with
  | zero => simp [pairs]
  | succ n => simp [pairs]; positivity

private theorem occ_le (n : ℕ) : occ n ≤ n := by
  unfold occ
  split <;> omega

private theorem occ_one (n : ℕ) : occ n ≤ 1 := by
  unfold occ
  split <;> omega

private theorem occ_bounds :
    (∑ x ∈ s, occ (a x)) ≤ s.card ∧ (∑ x ∈ s, occ (a x)) ≤ ∑ x ∈ s, a x := by
  constructor
  · simpa using (sum_le_sum (s := s) fun x _ => occ_one (a x))
  · exact sum_le_sum fun x _ => occ_le (a x)

private theorem delta_inactive (f : ℕ → ℝ) (hf : f 1 = 0)
    (h : hits s a = 0) : delta s a f = 0 := by
  by_cases hr : 2 ≤ s.card
  · simp only [hits, if_pos hr, card_eq_zero, filter_eq_empty_iff, not_not] at h
    have ha : ∑ x ∈ s, a x = s.card := by
      calc
        _ = ∑ _x ∈ s, (1 : ℕ) := sum_congr rfl fun x hx => h hx
        _ = _ := by simp
    have hz : ∑ x ∈ s, f (a x) = 0 := sum_eq_zero fun x hx => by rw [h hx, hf]
    simp [delta, ha, hz]
  · by_cases h0 : s.card = 0
    · rw [card_eq_zero.mp h0]
      simp [delta]
    obtain ⟨x, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    simp [delta, hf]

private theorem active {s : Finset X} {a : X → ℕ} (hh : hits s a ≠ 0) :
    2 ≤ s.card ∧ ∃ x ∈ s, a x ≠ 1 := by
  by_cases hr : 2 ≤ s.card
  · refine ⟨hr, ?_⟩
    rw [hits, if_pos hr] at hh
    obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    exact ⟨x, mem_filter.mp hx⟩
  · simp [hits, hr] at hh

private theorem weight_formula (M n : ℕ) :
    weight M n = pairs n - 2 * M * (1 - (occ n : ℝ)) := by
  by_cases hn : n = 0 <;> simp [weight, pairs, occ, hn]

private theorem weight_delta (M : ℕ) (hr : 2 ≤ s.card) :
    delta s a (weight M) =
      pairs (∑ x ∈ s, a x) - pairs s.card - (∑ x ∈ s, pairs (a x)) +
      2 * M * ((s.card : ℝ) - ↑(∑ x ∈ s, occ (a x)) -
        (1 - (occ (∑ x ∈ s, a x) : ℝ))) := by
  have h : occ s.card = 1 := if_neg (by omega)
  simp only [delta, weight_formula, h, Nat.cast_one, sum_sub_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul, Nat.cast_sum]
  ring

/-- Each occupied slot has at most the total excess above one in occupied slots. -/
private theorem pairs_bound :
    (∑ x ∈ s, pairs (a x)) ≤ (↑(∑ x ∈ s, a x) : ℝ) *
      (↑(∑ x ∈ s, a x) - ↑(∑ x ∈ s, occ (a x))) := by
  have hs : ∀ x ∈ s, (a x : ℝ) - ↑(occ (a x)) ≤
      ∑ y ∈ s, ((a y : ℝ) - ↑(occ (a y))) := by
    intro x hx
    exact single_le_sum (f := fun y => (a y : ℝ) - ↑(occ (a y)))
      (fun y _ => sub_nonneg.mpr (Nat.cast_le.mpr (occ_le (a y)))) hx
  simp only [sum_sub_distrib] at hs
  rw [Nat.cast_sum, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact le_trans (sub_le_sub_left (show (occ (a x) : ℝ) ≤ 1 by exact_mod_cast occ_one (a x)) _) (hs x hx)

private theorem occ_pos (ht : (∑ x ∈ s, a x) ≠ 0) :
    1 ≤ ∑ x ∈ s, occ (a x) := by
  apply Nat.one_le_iff_ne_zero.mpr
  intro h
  have hh := (sum_eq_zero_iff_of_nonneg (fun x (_ : x ∈ s) => Nat.zero_le (occ (a x)))).mp h
  apply ht
  refine sum_eq_zero fun x hx => ?_
  by_contra hne
  simpa [occ, hne] using hh x hx

private theorem occ_strict (hh : hits s a ≠ 0) :
    (∑ x ∈ s, occ (a x)) < s.card ∨ (∑ x ∈ s, occ (a x)) < ∑ x ∈ s, a x := by
  obtain ⟨x, hx, hne⟩ := (active hh).2
  by_cases hz : a x = 0
  · left
    have h : (∑ y ∈ s, occ (a y)) < ∑ _y ∈ s, (1 : ℕ) :=
      sum_lt_sum (fun y _ => occ_one (a y)) ⟨x, hx, by simp [occ, hz]⟩
    simpa using h
  · right
    exact sum_lt_sum (fun y _ => occ_le (a y))
      ⟨x, hx, by have := occ_one (a x); omega⟩

-- Here n counts occupied slots, t counts all points and r counts slots.
private theorem lower_arith {r n t M : ℕ} (hr : 2 ≤ r) (hm : r ≤ M)
    (hnr : n ≤ r) (hnt : n ≤ t) (hpos : t ≠ 0 → 1 ≤ n)
    (hstrict : n < r ∨ n < t) :
    1 ≤ pairs t - pairs r - (t : ℝ) * (t - (n : ℝ)) +
      2 * M * ((r : ℝ) - n - (1 - (occ t : ℝ))) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (r : ℝ) ≤ M := Nat.cast_le.mpr hm
  unfold pairs
  by_cases ht : t = 0
  · have hn : n = 0 := by omega
    simp only [ht, hn, occ, Nat.cast_zero]
    nlinarith only [hr', hm', mul_nonneg (show (0 : ℝ) ≤ 2 * M - r - 1 by linarith)
      (show (0 : ℝ) ≤ r - 1 by linarith)]
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hpos ht
  simp only [occ, if_neg ht, Nat.cast_one]
  by_cases h : n < r
  · have hz : (1 : ℝ) ≤ r - (n : ℝ) := by
      have : (n : ℝ) + 1 ≤ r := by exact_mod_cast (show n + 1 ≤ r from h)
      linarith
    have ht' : (n : ℝ) ≤ t := Nat.cast_le.mpr hnt
    have h₁ := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hn)
    have h₂ := one_le_mul_of_one_le_of_one_le hz (show (1 : ℝ) ≤ 2 * M - r - n + 1 by linarith)
    nlinarith only [h₁, h₂]
  · have he : n = r := by omega
    have hu : (r : ℝ) + 1 ≤ t := by exact_mod_cast (show r + 1 ≤ t by omega)
    rw [he]
    have hu' := one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ t - (r : ℝ) by linarith)
      (show (1 : ℝ) ≤ r - 1 by linarith)
    nlinarith only [hu']

private theorem positive_group {M : ℕ} (hm : s.card ≤ M) (hh : hits s a ≠ 0) :
    1 ≤ delta s a (weight M) := by
  have hr := (active hh).1
  obtain ⟨hnr, hnt⟩ := occ_bounds s a
  rw [weight_delta s a M hr]
  exact (lower_arith hr hm hnr hnt (occ_pos s a) (occ_strict s a hh)).trans
    (add_le_add (sub_le_sub le_rfl (pairs_bound s a)) le_rfl)

theorem mass_le {M L : ℕ} (hm : s.card ≤ M) (ha : ∀ x ∈ s, a x ≤ L) :
    (∑ x ∈ s, a x) ≤ M * L := by
  calc
    _ ≤ ∑ _x ∈ s, L := sum_le_sum ha
    _ = s.card * L := by simp
    _ ≤ _ := Nat.mul_le_mul_right L hm

private theorem upper_group {M k : ℕ} (hm : s.card ≤ M) (ha : ∀ x ∈ s, a x ≤ M ^ k)
    (hh : hits s a ≠ 0) :
    delta s a (weight M) ≤ (M : ℝ)^2 * ((M : ℝ)^(2*k) + 3) := by
  rw [weight_delta s a M (active hh).1]
  have ht : (↑(∑ x ∈ s, a x) : ℝ) ≤ M * (M : ℝ)^k := by
    exact_mod_cast mass_le s a hm ha
  have hq : pairs (∑ x ∈ s, a x) ≤ ((M : ℝ) * M^k)^2 := by
    unfold pairs
    have h0 : 0 ≤ (↑(∑ x ∈ s, a x) : ℝ) := Nat.cast_nonneg _
    nlinarith only [h0, mul_self_le_mul_self h0 ht]
  have hz : (s.card : ℝ) - ↑(∑ x ∈ s, occ (a x)) -
      (1 - (occ (∑ x ∈ s, a x) : ℝ)) ≤ M := by
    have h1 : (occ (∑ x ∈ s, a x) : ℝ) ≤ 1 := by exact_mod_cast occ_one _
    have h2 : (s.card : ℝ) ≤ M := Nat.cast_le.mpr hm
    linarith [Nat.cast_nonneg (α := ℝ) (∑ x ∈ s, occ (a x))]
  have hb := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ 2 * M by positivity)
  have hs : 0 ≤ ∑ x ∈ s, pairs (a x) := sum_nonneg fun _ _ => pairs_nonneg _
  rw [Nat.mul_comm 2 k, pow_mul]
  nlinarith only [hq, hb, hs, pairs_nonneg s.card, sq_nonneg (M : ℝ)]

/-- On one group, both bounds scale with the number of exceptional points. -/
theorem group_bounds {M k : ℕ} (hM : 2 ≤ M) (hm : s.card ≤ M) (ha : ∀ x ∈ s, a x ≤ M ^ k) :
    (hits s a : ℝ) / M ≤ delta s a (weight M) ∧
    delta s a (weight M) ≤ (M : ℝ)^2 * ((M : ℝ)^(2*k) + 3) * hits s a := by
  by_cases hh : hits s a = 0
  · have he := delta_inactive s a (weight M) (by simp [weight]) hh
    simp [hh, he]
  have hle : hits s a ≤ M := by
    rw [hits, if_pos (active hh).1]
    exact (card_filter_le _ _).trans hm
  have hp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h1 : (1 : ℝ) ≤ hits s a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
  exact ⟨((div_le_one hp).mpr (Nat.cast_le.mpr hle)).trans (positive_group s a hm hh),
    (upper_group s a hm ha hh).trans (le_mul_of_one_le_right (by positivity) h1)⟩

/-- Explicit bound, independent of the space and the map. -/
def statBound (M k : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ((M : ℝ) + 2) * ∑ n ∈ range (M * M^k + M + M^k + 1), |φ n - φ 1|

theorem statBound_nonneg (M k : ℕ) (φ : ℕ → ℝ) : 0 ≤ statBound M k φ := by
  unfold statBound
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

theorem group_stat {M k : ℕ} (hm : s.card ≤ M) (ha : ∀ x ∈ s, a x ≤ M ^ k) (φ : ℕ → ℝ) :
    |delta s a (fun n => φ n - φ 1)| ≤ statBound M k φ * hits s a := by
  by_cases hh : hits s a = 0
  · have he := delta_inactive s a (fun n => φ n - φ 1) (by simp) hh
    simp [hh, he]
  have h1 : (1 : ℝ) ≤ hits s a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
  apply le_trans _ (le_mul_of_one_le_right (statBound_nonneg M k φ) h1)
  let A := ∑ n ∈ range (M * M^k + M + M^k + 1), |φ n - φ 1|
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hb (n : ℕ) (hn : n ≤ M * M^k + M + M^k) : |φ n - φ 1| ≤ A :=
    single_le_sum (f := fun i => |φ i - φ 1|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega))
  have ht := mass_le s a hm ha
  have hsum : |∑ x ∈ s, (φ (a x) - φ 1)| ≤ (M : ℝ) * A := by
    calc
      _ ≤ ∑ x ∈ s, |φ (a x) - φ 1| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s, A := sum_le_sum fun x hx => hb _ (by have := ha x hx; omega)
      _ = (s.card : ℝ) * A := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hA
  unfold delta
  refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) hsum |>.trans ?_)
  change _ ≤ ((M : ℝ) + 2) * A
  linarith [hb (∑ x ∈ s, a x) (by omega), hb s.card (by omega)]

end
end P2A.Defect
