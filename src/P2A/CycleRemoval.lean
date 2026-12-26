import P2A.BudgetWalk
import Mathlib.Data.List.Nodup

/-! Exact simple-cycle removal and discrete bounds for budgeted walks. -/
namespace P2A.CycleRemoval

open P2A.BudgetWalk

universe u
variable {V : Type u} (cost : V → V → Option ℕ)

/-- The list records one source for each traversed edge. The terminal
vertex is separate, so the full vertex sequence is xs ++ [a]. -/
def Trace : V → List V → V → ℕ → Prop
  | s, [], a, q => s = a ∧ q = 0
  | s, x :: xs, a, q => x = s ∧ ∃ b w p,
      cost s b = some w ∧ Trace b xs a p ∧ q = w + p

variable {s a b z : V} {xs ys : List V} {q p n : ℕ}

theorem join (left : Trace cost s xs b q) (right : Trace cost b ys a p) :
    Trace cost s (xs ++ ys) a (q+p) := by
  induction xs generalizing s q with
  | nil =>
    obtain ⟨rfl, rfl⟩ := (show s = b ∧ q = 0 from left)
    simpa using right
  | cons x xs ih =>
    simp only [Trace] at left
    obtain ⟨rfl, u, w, v, edge, tail, rfl⟩ := left
    simp only [List.cons_append, Trace]
    exact ⟨trivial, u, w, v+p, edge, ih tail, Nat.add_assoc _ _ _⟩

/-- Appending a trace to a walk adds edges, counting the join only once. -/
theorem follow (walk : Walk cost s b q n) (tr : Trace cost b xs a p) :
    Walk cost s a (q+p) (n+xs.length) := by
  induction xs generalizing b q n p with
  | nil =>
    obtain ⟨rfl, rfl⟩ := (show b = a ∧ p = 0 from tr)
    simpa using walk
  | cons x xs ih =>
    simp only [Trace] at tr
    obtain ⟨rfl, u, w, v, edge, tail, rfl⟩ := tr
    have next := ih (walk.snoc edge) tail
    rw [List.length_cons, ← Nat.add_assoc q w v,
      show n + (xs.length + 1) = n + 1 + xs.length by omega]
    exact next

theorem walk_iff :
    Walk cost s a q n ↔ ∃ xs, Trace cost s xs a q ∧ n = xs.length + 1 := by
  constructor
  · intro walk
    induction walk with
    | single => exact ⟨[], ⟨rfl, rfl⟩, rfl⟩
    | @snoc b a q n w prev edge ih =>
      obtain ⟨xs, tr, len⟩ := ih
      have last : Trace cost b [b] a w :=
        ⟨rfl, a, w, 0, edge, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨xs ++ [b], join cost tr last, by simp [len]⟩
  · rintro ⟨xs, tr, rfl⟩
    have work := follow cost (Walk.single (cost := cost) (s := s)) tr
    simpa only [Nat.zero_add, Nat.add_comm 1] using work

/-- A cut at any occurrence, including the terminal vertex. -/
theorem cut (tr : Trace cost s xs a q) (hz : z ∈ xs ++ [a]) :
    ∃ l r i j, xs = l ++ r ∧ q = i+j ∧ Trace cost s l z i ∧ Trace cost z r a j := by
  induction xs generalizing s q with
  | nil =>
    simp only [List.nil_append, List.mem_singleton] at hz
    subst z
    exact ⟨[], [], q, 0, rfl, rfl, tr, ⟨rfl, rfl⟩⟩
  | cons x xs ih =>
    simp only [List.cons_append, List.mem_cons] at hz
    simp only [Trace] at tr
    obtain ⟨eq, u, w, v, edge, tail, rfl⟩ := tr
    subst x
    rcases hz with eq | later
    · subst z
      exact ⟨[], s :: xs, 0, w+v, rfl, (Nat.zero_add _).symm,
        ⟨rfl, rfl⟩, ⟨rfl, u, w, v, edge, tail, rfl⟩⟩
    · obtain ⟨l, r, i, j, rfl, rfl, pre, post⟩ := ih tail later
      exact ⟨s :: l, r, w+i, j, rfl, (Nat.add_assoc _ _ _).symm,
        ⟨rfl, u, w, i, edge, pre, rfl⟩, post⟩

/-- The nonempty source list of a simple cycle has no duplicate.
The terminal vertex is exactly its start. A loop is allowed. -/
def Simple (z : V) (w k : ℕ) : Prop :=
  ∃ mid : List V, Trace cost z mid z w ∧ mid.Nodup ∧ 0 < mid.length ∧ k = mid.length

/-- Recurse past the first vertex if the tail repeats. Otherwise the
only repetition is the first vertex returning in a simple tail. -/
theorem split_repeat (tr : Trace cost s xs a q) (dup : ¬ (xs ++ [a]).Nodup) :
    ∃ (z : V) (l mid r : List V) (i w j : ℕ),
      xs = l ++ (mid ++ r) ∧ q = i + (w+j) ∧
      Trace cost s l z i ∧ Trace cost z mid z w ∧ Trace cost z r a j ∧
      mid.Nodup ∧ 0 < mid.length := by
  induction xs generalizing s q with
  | nil => simp at dup
  | cons x xs ih =>
    simp only [Trace] at tr
    obtain ⟨eq, u, c, v, edge, tail, rfl⟩ := tr
    subst x
    by_cases nd : (xs ++ [a]).Nodup
    · have hit : s ∈ xs ++ [a] := by
        by_contra miss
        exact dup (List.nodup_cons.mpr ⟨miss, nd⟩)
      obtain ⟨l, r, i, j, rfl, rfl, pre, post⟩ := cut cost tail hit
      have start : s ∈ r ++ [a] := by
        cases r with
        | nil =>
          have e : s = a := (show s = a ∧ j = 0 from post).1
          simp [e]
        | cons y ys =>
          simp only [Trace] at post
          exact List.mem_cons.mpr (Or.inl post.1.symm)
      rw [List.append_assoc] at nd
      obtain ⟨nl, _, dis⟩ := List.nodup_append.mp nd
      have fresh : s ∉ l := fun hs => dis s hs s start rfl
      exact ⟨s, [], s :: l, r, 0, c+i, j, rfl, by omega, ⟨rfl, rfl⟩,
        ⟨rfl, u, c, i, edge, pre, rfl⟩, post, List.nodup_cons.mpr ⟨fresh, nl⟩,
        Nat.succ_pos _⟩
    · obtain ⟨z, l, mid, r, i, w, j, rfl, rfl, pre, cyc, post, simpC, pos⟩ :=
        ih tail nd
      exact ⟨z, s :: l, mid, r, c+i, w, j, rfl, by omega,
        ⟨rfl, u, c, i, edge, pre, rfl⟩, cyc, post, simpC, pos⟩

/-- Deletion preserves endpoints. Both displayed additions are exact,
with lengths counting edges rather than the two shared vertex visits. -/
theorem remove (tr : Trace cost s xs a q) (dup : ¬ (xs ++ [a]).Nodup) :
    ∃ z w k v m, Simple cost z w k ∧ Walk cost z z w (k+1) ∧
      Walk cost s a v (m+1) ∧ q = v+w ∧ xs.length = m+k ∧ 0 < k := by
  obtain ⟨z, l, mid, r, i, w, j, rfl, rfl, pre, cyc, post, nd, pos⟩ :=
    split_repeat cost tr dup
  refine ⟨z, w, mid.length, i+j, (l++r).length, ⟨mid, cyc, nd, pos, rfl⟩,
    (walk_iff cost).mpr ⟨mid, cyc, rfl⟩,
    (walk_iff cost).mpr ⟨l++r, join cost pre post, rfl⟩, by omega, ?_, pos⟩
  simp only [List.length_append]
  omega

variable [Fintype V] (rank : V → Fin (Fintype.card V))

/-- Each free edge strictly increases the rank. -/
theorem free_run (up : Ranked cost rank) (walk : Walk cost s a q n) (free : q = 0) :
    (rank s).val + n ≤ (rank a).val + 1 := by
  induction walk with
  | single => exact le_rfl
  | @snoc b a q n w prev edge ih =>
    have h := ih (by omega)
    have inc := up b a (by simpa only [show w = 0 by omega] using edge)
    omega

theorem closed_positive (up : Ranked cost rank) (walk : Walk cost z z q n)
    (nontrivial : 1 < n) : 0 < q := by
  by_contra zero
  have h := free_run cost rank up walk (by omega)
  omega

theorem distinct_bound (nd : xs.Nodup) : xs.length ≤ Fintype.card V := by
  classical
  rw [← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_univ _

theorem simple_bound (cyc : Simple cost z q n) : n ≤ Fintype.card V := by
  obtain ⟨mid, _, nd, _, rfl⟩ := cyc
  exact distinct_bound nd

/-- In the absence of simple directed cycles every vertex occurs at most once. -/
theorem acyclic_visits (acyc : ∀ z w k, ¬ Simple cost z w k)
    (walk : Walk cost s a q n) : n ≤ Fintype.card V := by
  obtain ⟨xs, tr, rfl⟩ := (walk_iff cost).mp walk
  have nd : (xs ++ [a]).Nodup := by
    by_contra dup
    obtain ⟨z, w, k, _, _, cyc, _⟩ := remove cost tr dup
    exact acyc z w k cyc
  simpa using distinct_bound nd

variable [Nonempty V]

theorem acyclic_B (up : Ranked cost rank) (acyc : ∀ z w k, ¬ Simple cost z w k)
    (T : ℕ) : B cost T ≤ Fintype.card V := by
  obtain ⟨_, _, _, _, walk, _⟩ := (global_spec cost rank up T).1
  exact acyclic_visits cost acyc walk

/-- The eventual comparison stays an explicit hypothesis. -/
theorem stabilizes (up : Ranked cost rank) (acyc : ∀ z w k, ¬ Simple cost z w k)
    (h : ℕ → ℕ) (mono : Monotone h) (L K : ℕ)
    (eventual : ∃ N, ∀ t ≥ N, h t ≤ B cost (t-L) + K) :
    ∃ m, ∀ t ≥ m, h t = h m := by
  obtain ⟨N, cap⟩ := eventual
  let P := fun n => ∃ t ≥ N, h t = n
  have bound : ∀ n, P n → n ≤ Fintype.card V + K := by
    rintro _ ⟨t, ht, rfl⟩
    exact (cap t ht).trans (Nat.add_le_add_right (acyclic_B cost rank up acyc _) K)
  obtain ⟨⟨m, hm, eq⟩, top⟩ :=
    best_spec P ⟨h N, N, le_rfl, rfl⟩ (Fintype.card V + K) bound
  refine ⟨m, fun t ht => le_antisymm ?_ (mono ht)⟩
  rw [eq]
  exact top _ ⟨t, hm.trans ht, rfl⟩

omit [Nonempty V] in
/-- Strip simple cycles by induction on visits. The residual path pays
one copy of the vertex bound, regardless of the number of pieces. -/
theorem walk_bound (r d : ℕ)
    (rate : ∀ z w k, Simple cost z w k → d*k ≤ r*w)
    (walk : Walk cost s a q n) :
    d*n ≤ d*Fintype.card V + r*q := by
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    obtain ⟨xs, tr, len⟩ := (walk_iff cost).mp walk
    by_cases nd : (xs ++ [a]).Nodup
    · have le : n ≤ Fintype.card V := by simpa [len] using distinct_bound nd
      exact (Nat.mul_le_mul_left d le).trans (Nat.le_add_right _ _)
    · obtain ⟨z, w, k, v, m, cyc, _, rest, wt, edges, pos⟩ := remove cost tr nd
      have smaller := ih (m+1) (by omega) rest
      have charge := rate z w k cyc
      rw [show n = m+1+k by omega, Nat.mul_add d, wt, Nat.mul_add r]
      omega

theorem upper (up : Ranked cost rank) (r d : ℕ)
    (rate : ∀ z w k, Simple cost z w k → d*k ≤ r*w) (T : ℕ) :
    d * B cost T ≤ d * Fintype.card V + r * T := by
  obtain ⟨_, _, _, _, walk, le⟩ := (global_spec cost rank up T).1
  exact (walk_bound cost r d rate walk).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left r le) _)

omit [Fintype V] [Nonempty V] in
theorem copies {r d : ℕ} (cycle : Walk cost z z d (r+1)) (m : ℕ) :
    Walk cost z z (d*m) (1+r*m) := by
  obtain ⟨xs, tr, len⟩ := (walk_iff cost).mp cycle
  induction m with
  | zero => simpa using (show Walk cost z z 0 1 from .single)
  | succ m ih =>
    have ext := follow cost ih tr
    rw [show xs.length = r from (Nat.succ.inj len).symm] at ext
    rw [Nat.mul_succ, Nat.mul_succ, ← Nat.add_assoc]
    exact ext

theorem lower (up : Ranked cost rank) {r d : ℕ}
    (cycle : Walk cost z z d (r+1)) (T : ℕ) :
    1 + r*(T/d) ≤ B cost T := by
  have fit : Feasible cost z T (1+r*(T/d)) :=
    ⟨z, _, copies cost cycle (T/d), Nat.mul_div_le T d⟩
  exact ((end_spec cost rank up z T).2 _ fit).trans ((global_spec cost rank up T).2 z)

end P2A.CycleRemoval
