import P2A.Collar
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-! Ambiguous outputs of iterated maps and full-line left-permutive rules. -/
namespace P2A.AmbiguityUnion
open P2A.Core
universe u

section Maps
variable {B : Type u} (F : B → B)

/-- Points having two distinct depth-t antecedents. -/
def M (t : ℕ) : Set B :=
  {y | ∃ x z, x ≠ z ∧ F^[t] x = y ∧ F^[t] z = y}

theorem zero : M F 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro y ⟨x, z, ne, hx, hz⟩
  exact ne (hx.trans hz.symm)

/-- Split at the output of the first t steps. Surjectivity is needed
only to lift a pair that is still distinct at the split. -/
theorem split (hf : Function.Surjective F) (s t : ℕ) :
    M F (s + t) = M F s ∪ F^[s] '' M F t := by
  ext y
  constructor
  · rintro ⟨x, z, ne, hx, hz⟩
    rw [Function.iterate_add_apply] at hx hz
    by_cases h : F^[t] x = F^[t] z
    · exact Or.inr ⟨F^[t] z, ⟨x, z, ne, h, rfl⟩, hz⟩
    · exact Or.inl ⟨_, _, h, hx, hz⟩
  · rintro (⟨a, b, ne, ha, hb⟩ | ⟨c, ⟨x, z, ne, hx, hz⟩, hc⟩)
    · obtain ⟨x, hx⟩ := hf.iterate t a
      obtain ⟨z, hz⟩ := hf.iterate t b
      refine ⟨x, z, fun eq => ne (hx.symm.trans ((congrArg (F^[t]) eq).trans hz)), ?_, ?_⟩
      · rw [Function.iterate_add_apply, hx, ha]
      · rw [Function.iterate_add_apply, hz, hb]
    · refine ⟨x, z, ne, ?_, ?_⟩
      · rw [Function.iterate_add_apply, hx, hc]
      · rw [Function.iterate_add_apply, hz, hc]

theorem monotone (hf : Function.Surjective F) : Monotone (M F) := by
  intro s t h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [split F hf s k]
  exact Set.subset_union_left

/-- Each additional step adds the next forward image of the depth-one set. -/
theorem images (hf : Function.Surjective F) (t : ℕ) :
    M F t = ⋃ j < t, F^[j] '' M F 1 := by
  induction t with
  | zero => simp [zero]
  | succ t ih =>
    rw [split F hf t 1, ih]
    ext y
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨j, hj, hy⟩ | hy)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hy⟩
      · exact ⟨t, Nat.lt_succ_self t, hy⟩
    · rintro ⟨j, hj, hy⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inl ⟨j, h, hy⟩
      · exact Or.inr hy

end Maps

section Lines
variable {A : Type u} [Fintype A] (f : Rule A)

/-- Solve an arbitrary finite set of output constraints while keeping
the input fixed off that set. Solve the least site last. -/
theorem finite_solve (y b : Line A) (S : Finset ℤ) :
    ∃ x : Line A, (∀ i ∈ S, f.onLine x i = y i) ∧ ∀ i ∉ S, x i = b i := by
  suffices aux : ∀ n : ℕ, ∀ T : Finset ℤ, T.card ≤ n →
      ∃ x : Line A, (∀ i ∈ T, f.onLine x i = y i) ∧ ∀ i ∉ T, x i = b i from
    aux _ S le_rfl
  intro n
  induction n with
  | zero =>
    intro T ht
    have h : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    subst T
    exact ⟨b, by simp, by simp⟩
  | succ n ih =>
    intro T ht
    by_cases hn : T.Nonempty
    · let i := T.min' hn
      have hi : i ∈ T := T.min'_mem hn
      obtain ⟨x, hx, hb⟩ := ih (T.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
      let c : Fin f.span → A := fun j => x (i + (j.val : ℤ) + 1)
      let z : Line A := fun k => if k = i then (f.perm c).symm (y i) else x k
      have right (k : ℤ) (hk : i < k) : z k = x k := if_neg hk.ne'
      have context (k : ℤ) (hk : i ≤ k) :
          (fun j : Fin f.span => z (k + (j.val : ℤ) + 1)) =
          (fun j : Fin f.span => x (k + (j.val : ℤ) + 1)) := by
        funext j
        exact right _ (by omega)
      refine ⟨z, ?_, ?_⟩
      · intro k hk
        have hle : i ≤ k := T.min'_le k hk
        rw [Rule.onLine, context k hle]
        rcases hle.eq_or_lt with eq | lt
        · subst k
          change f.perm c (z i) = y i
          exact (congrArg (f.perm c) (if_pos (rfl : i = i) :
            z i = (f.perm c).symm (y i))).trans ((f.perm c).apply_symm_apply _)
        · rw [right k lt]
          exact hx k (Finset.mem_erase.mpr ⟨lt.ne', hk⟩)
      · intro k hk
        have ne : k ≠ i := fun h => hk (h.symm ▸ hi)
        exact (if_neg ne : z k = x k).trans (hb k fun h => hk (Finset.mem_erase.mp h).2)
    · have h : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst T
      exact ⟨b, by simp, by simp⟩

/-- A failure to have a global preimage would be detected at finitely
many sites by compactness of the full product of finite alphabets. -/
theorem onto : Function.Surjective f.onLine := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  intro y
  let U : ℤ → Set (Line A) := fun i => {x | f.onLine x i ≠ y i}
  have op (i : ℤ) : IsOpen (U i) := by
    have ctx : Continuous (fun x : Line A => fun j : Fin f.span =>
        x (i + (j.val : ℤ) + 1)) := continuous_pi fun _ => continuous_apply _
    have loc : Continuous (fun p : (Fin f.span → A) × A => f.perm p.1 p.2) :=
      continuous_of_discreteTopology
    have cont : Continuous (fun x : Line A => f.onLine x i) :=
      loc.comp (ctx.prodMk (continuous_apply i))
    exact (isClosed_eq cont (continuous_const (y := y i))).isOpen_compl
  by_contra h
  have cover : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    by_contra miss
    apply h
    refine ⟨x, ?_⟩
    funext i
    by_contra ne
    exact miss (Set.mem_iUnion.mpr ⟨i, ne⟩)
  obtain ⟨S, hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  obtain ⟨x, hx, _⟩ := finite_solve f y y S
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, bad⟩ := Set.mem_iUnion.mp hi
  exact bad (hx i his)

/-- The full-line ambiguity sets in the rule's depth convention. -/
def ambiguous (t : Depth) : Set (Line A) :=
  {y | ∃ x z, x ≠ z ∧ f.lineAt t x = y ∧ f.lineAt t z = y}

theorem line_union (t : Depth) :
    ambiguous f t = ⋃ j < t.val, f.lineAt ⟨j⟩ '' ambiguous f ⟨1⟩ :=
  images f.onLine (onto f) t.val

end Lines
end P2A.AmbiguityUnion
