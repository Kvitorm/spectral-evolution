import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain

/-! Packing positions with prescribed positive gaps on a finite interval. -/

namespace P2A.GapPacking

/-- An occupied interval has at least one selected position. Only neighboring
entries are constrained by the gap set. -/
def Chain (D : Finset ℕ) (t : ℕ) (xs : List ℕ) : Prop :=
  xs ≠ [] ∧ (∀ x ∈ xs, 1 ≤ x ∧ x ≤ t) ∧
    xs.IsChain (fun x y => x < y ∧ y - x ∈ D)

/-- The minimum is taken over the whole horizon, even when no step fits at t. -/
def capacity (D : Finset ℕ) (t : ℕ) : ℕ :=
  if h : D.Nonempty then 1 + (t - 1) / D.min' h else 1

/-- Sharp packing, without any additive closure assumption. -/
theorem sharp {T t : ℕ} {D : Finset ℕ}
    (allowed : ∀ g ∈ D, 1 ≤ g ∧ g < T) (ht : 1 ≤ t) (_fit : t ≤ T) :
    (∀ xs, Chain D t xs → xs.length ≤ capacity D t) ∧
    ∃ xs, Chain D t xs ∧ xs.length = capacity D t := by
  by_cases h : D.Nonempty
  · let d := D.min' h
    have hd : d ∈ D := D.min'_mem h
    have hp : 0 < d := (allowed d hd).1
    have formula : capacity D t = 1 + (t - 1) / d := by rw [capacity, dif_pos h]
    rw [formula]
    have span : ∀ (ys : List ℕ) (x : ℕ), Chain D t (x :: ys) →
        x + ys.length * d ≤ t := by
      intro ys
      induction ys with
      | nil =>
        intro x hx
        simpa using (hx.2.1 x (by simp)).2
      | cons y ys ih =>
        intro x hx
        obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp hx.2.2
        have le : d ≤ y - x := D.min'_le _ step.2
        have bound := ih y ⟨by simp, fun z hz =>
          hx.2.1 z (List.mem_cons_of_mem x hz), rest⟩
        rw [List.length_cons, Nat.succ_mul]
        omega
    constructor
    · intro xs hx
      cases xs with
      | nil => exact (hx.1 rfl).elim
      | cons x ys =>
        have b := span ys x hx
        have start := (hx.2.1 x (by simp)).1
        have steps : ys.length ≤ (t - 1) / d :=
          (Nat.le_div_iff_mul_le hp).mpr (by omega)
        rw [List.length_cons]
        omega
    · have build : ∀ n x : ℕ, 1 ≤ x → x + n * d ≤ t →
          ∃ ys, Chain D t (x :: ys) ∧ ys.length = n := by
        intro n
        induction n with
        | zero =>
          intro x hx last
          simp only [Nat.zero_mul, Nat.add_zero] at last
          exact ⟨[], by simp [Chain, hx, last], rfl⟩
        | succ n ih =>
          intro x hx last
          rw [Nat.succ_mul] at last
          obtain ⟨ys, tail, len⟩ := ih (x + d) (by omega) (by omega)
          refine ⟨(x + d) :: ys, ⟨by simp, ?_, ?_⟩, by simp [len]⟩
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | mem
            · exact ⟨hx, by omega⟩
            · exact tail.2.1 z mem
          · exact List.isChain_cons_cons.mpr
              ⟨⟨by omega, by simpa using hd⟩, tail.2.2⟩
      have b := Nat.div_mul_le_self (t - 1) d
      obtain ⟨ys, hy, len⟩ := build ((t - 1) / d) 1 le_rfl (by omega)
      exact ⟨1 :: ys, hy, by rw [List.length_cons, len, Nat.add_comm]⟩
  · rw [capacity, dif_neg h]
    constructor
    · intro xs hx
      match xs with
      | [] => exact (hx.1 rfl).elim
      | [_] => exact le_rfl
      | x :: y :: ys =>
        exact (h ⟨y - x, (List.isChain_cons_cons.mp hx.2.2).1.2⟩).elim
    · exact ⟨[1], by simp [Chain, ht], rfl⟩

/-- Truncated addition suffices because every span is strictly below T. -/
theorem pairwise {T t : ℕ} {D : Finset ℕ} {xs : List ℕ}
    (fit : t ≤ T) (add : ∀ a ∈ D, ∀ b ∈ D, a + b < T → a + b ∈ D)
    (hc : Chain D t xs) :
    xs.Pairwise (fun x y => x < y ∧ y - x ∈ D) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨step, rest⟩ := List.isChain_cons_cons.mp hc.2.2
      have tail := ih ⟨by simp, fun z hz =>
        hc.2.1 z (List.mem_cons_of_mem x hz), rest⟩
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact step
      · have next := (List.pairwise_cons.mp tail).1 z mem
        have low := (hc.2.1 x (by simp)).1
        have high := (hc.2.1 z (by simp [mem])).2
        have xy := step.1
        have yz := next.1
        refine ⟨lt_trans xy yz, ?_⟩
        have sum := add _ step.2 _ next.2 (by omega)
        rwa [show y - x + (z - y) = z - x by omega] at sum

end P2A.GapPacking
