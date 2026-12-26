import Mathlib.Data.Fintype.Card

/-!
# Budgeted walks on a finite directed graph

An absent edge is none. A present edge has a natural cost.
A rank certificate is needed only for the bounds and well-foundedness.
-/

namespace P2A.BudgetWalk

universe u
variable {V : Type u} (cost : V → V → Option ℕ)

/-- A walk from s to a with exact cost q and n vertex visits.
The start is fixed throughout a derivation. Repetitions are allowed. -/
inductive Walk (s : V) : V → ℕ → ℕ → Prop where
  | single : Walk s s 0 1
  | snoc {b a : V} {q n c : ℕ} :
      Walk s b q n → cost b a = some c → Walk s a (q + c) (n + 1)

/-- Feasible score at an endpoint, with the start existentially quantified. -/
def Feasible (a : V) (T n : ℕ) : Prop :=
  ∃ (s : V) (q : ℕ), Walk cost s a q n ∧ q ≤ T

variable [Fintype V] (rank : V → Fin (Fintype.card V))

/-- Only free edges have a ranking constraint. -/
def Ranked : Prop :=
  ∀ b a, cost b a = some 0 → (rank b).val < (rank a).val

/-- The sharper bound retains the current rank inside the last free run. -/
theorem potential (up : Ranked cost rank) {s a : V} {q n : ℕ}
    (p : Walk cost s a q n) :
    n ≤ Fintype.card V * q + (rank a).val + 1 := by
  induction p with
  | single => simp
  | @snoc b a q n c prev edge ih =>
    rw [Nat.mul_add]
    by_cases z : c = 0
    · subst c
      have step := up b a edge
      rw [Nat.mul_zero]
      omega
    · have pay : Fintype.card V ≤ Fintype.card V * c := by
        simpa using Nat.mul_le_mul_left (Fintype.card V) (show 1 ≤ c by omega)
      have top := (rank b).isLt
      omega

/-- A budget of T permits at most T+1 runs of at most the vertex count. -/
theorem score_le (up : Ranked cost rank) {a : V} {T n : ℕ}
    (ok : Feasible cost a T n) : n ≤ Fintype.card V * (T + 1) := by
  obtain ⟨s,q,p,le⟩ := ok
  have bound := potential cost rank up p
  have mono := Nat.mul_le_mul_left (Fintype.card V) le
  have top := (rank a).isLt
  rw [Nat.mul_succ]
  omega

/-- The value of a maximum when it exists, with a total fallback off domain. -/
noncomputable def best (p : ℕ → Prop) : ℕ := by
  classical
  exact if ex : ∃ m, p m ∧ ∀ n, p n → n ≤ m then Classical.choose ex else 0

theorem best_spec (p : ℕ → Prop) (exists_score : ∃ n, p n)
    (bound : ℕ) (bounded : ∀ n, p n → n ≤ bound) :
    p (best p) ∧ ∀ n, p n → n ≤ best p := by
  classical
  have ex : ∃ m, p m ∧ ∀ n, p n → n ≤ m := by
    induction bound with
    | zero =>
      obtain ⟨n,hn⟩ := exists_score
      have eq := Nat.eq_zero_of_le_zero (bounded n hn)
      exact ⟨0, eq ▸ hn, bounded⟩
    | succ k ih =>
      by_cases yes : p (k+1)
      · exact ⟨k+1, yes, bounded⟩
      · apply ih
        intro n hn
        have le := bounded n hn
        have ne : n ≠ k+1 := fun eq => yes (eq ▸ hn)
        omega
  unfold best
  rw [dif_pos ex]
  exact Classical.choose_spec ex

/-- Optimal score at a fixed end, for natural budgets only. -/
noncomputable def Ba (a : V) (T : ℕ) : ℕ := best (Feasible cost a T)

/-- Optimize over the end as well. -/
noncomputable def B (T : ℕ) : ℕ := best (fun n => ∃ a, Ba cost a T = n)

theorem end_spec (up : Ranked cost rank) (a : V) (T : ℕ) :
    Feasible cost a T (Ba cost a T) ∧
    ∀ n, Feasible cost a T n → n ≤ Ba cost a T :=
  best_spec (Feasible cost a T) ⟨1, a, 0, .single, Nat.zero_le _⟩
    (Fintype.card V * (T+1)) (fun _ ok => score_le cost rank up ok)

theorem end_laws (up : Ranked cost rank) (a : V) (T : ℕ) :
    1 ≤ Ba cost a T ∧ ∀ U, T ≤ U → Ba cost a T ≤ Ba cost a U := by
  obtain ⟨⟨s,q,p,le⟩,maximal⟩ := end_spec cost rank up a T
  refine ⟨maximal 1 ⟨a,0,.single,Nat.zero_le _⟩, ?_⟩
  intro U h
  exact (end_spec cost rank up a U).2 _ ⟨s,q,p,le.trans h⟩

variable [Nonempty V]

/-- The global value is realized by a walk, and dominates every endpoint. -/
theorem global_spec (up : Ranked cost rank) (T : ℕ) :
    (∃ a, Ba cost a T = B cost T ∧ Feasible cost a T (B cost T)) ∧
    ∀ a, Ba cost a T ≤ B cost T := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have cert := best_spec (fun n => ∃ a, Ba cost a T = n)
    ⟨_, v, rfl⟩ (Fintype.card V * (T+1)) (by
      rintro _ ⟨a,rfl⟩
      exact score_le cost rank up (end_spec cost rank up a T).1)
  obtain ⟨⟨a,eq⟩,maximal⟩ := cert
  change Ba cost a T = B cost T at eq
  exact ⟨⟨a,eq,eq ▸ (end_spec cost rank up a T).1⟩,fun x => maximal _ ⟨x,rfl⟩⟩

theorem global_laws (up : Ranked cost rank) (T : ℕ) :
    1 ≤ B cost T ∧ ∀ U, T ≤ U → B cost T ≤ B cost U := by
  obtain ⟨a,eq,_⟩ := (global_spec cost rank up T).1
  rw [← eq]
  have laws := end_laws cost rank up a T
  exact ⟨laws.1,fun U h => (laws.2 U h).trans ((global_spec cost rank up U).2 a)⟩

/-- Each state must dominate all candidates and equal one of them.
The filtering condition also admits edges of cost zero. -/
def Solves (F : V → ℕ → ℕ) : Prop :=
  ∀ a T, 1 ≤ F a T ∧
    (∀ b c, cost b a = some c → c ≤ T → 1 + F b (T-c) ≤ F a T) ∧
    (F a T = 1 ∨ ∃ b c, cost b a = some c ∧ c ≤ T ∧ F a T = 1 + F b (T-c))

omit [Nonempty V] in
/-- Append the given edge to an optimal prefix. -/
theorem append_le (up : Ranked cost rank) {b a : V} {c T : ℕ}
    (edge : cost b a = some c) (pay : c ≤ T) :
    1 + Ba cost b (T-c) ≤ Ba cost a T := by
  obtain ⟨s,q,p,le⟩ := (end_spec cost rank up b (T-c)).1
  rw [Nat.add_comm 1]
  exact (end_spec cost rank up a T).2 _ ⟨s,q+c,.snoc p edge,by omega⟩

omit [Nonempty V] in
/-- Decompose an arbitrary feasible walk at its final edge. -/
theorem last_edge (up : Ranked cost rank) {a : V} {T n : ℕ}
    (ok : Feasible cost a T n) :
    n = 1 ∨ ∃ b c, cost b a = some c ∧ c ≤ T ∧ n ≤ 1 + Ba cost b (T-c) := by
  obtain ⟨s,q,p,le⟩ := ok
  cases p with
  | single => exact Or.inl rfl
  | @snoc b a q n c prev edge =>
    have bound := (end_spec cost rank up b (T-c)).2 n ⟨s,q,prev,by omega⟩
    exact Or.inr ⟨b,c,edge,by omega,by omega⟩

omit [Nonempty V] in
theorem recurrence (up : Ranked cost rank) : Solves cost (Ba cost) := by
  intro a T
  refine ⟨(end_laws cost rank up a T).1,fun _ _ e p => append_le cost rank up e p,?_⟩
  rcases last_edge cost rank up (end_spec cost rank up a T).1 with eq | ⟨b,c,e,p,le⟩
  · exact Or.inl eq
  · exact Or.inr ⟨b,c,e,p,le_antisymm le (append_le cost rank up e p)⟩

omit [Nonempty V] in
/-- Strict lexicographic decrease of (remaining budget, terminal rank). -/
theorem decrease (up : Ranked cost rank) {b a : V} {c T : ℕ}
    (edge : cost b a = some c) (pay : c ≤ T) :
    T-c < T ∨ (T-c = T ∧ (rank b).val < (rank a).val) := by
  by_cases zero : c = 0
  · subst c
    exact Or.inr ⟨rfl,up b a edge⟩
  · exact Or.inl (by omega)

omit [Fintype V] [Nonempty V] in
/-- Comparison at a state needs agreement only at its affordable predecessors. -/
theorem local_le {F G : V → ℕ → ℕ} (hf : Solves cost F) (hg : Solves cost G)
    (a : V) (T : ℕ)
    (agree : ∀ b c, cost b a = some c → c ≤ T → F b (T-c) = G b (T-c)) :
    F a T ≤ G a T := by
  rcases (hf a T).2.2 with singleton | ⟨b,c,e,p,eq⟩
  · exact singleton.le.trans (hg a T).1
  · rw [eq, agree b c e p]
    exact (hg a T).2.1 b c e p

omit [Nonempty V] in
/-- Induct on budget and, at unchanged budget, on terminal rank. -/
theorem unique (up : Ranked cost rank) {F G : V → ℕ → ℕ}
    (hf : Solves cost F) (hg : Solves cost G) : F = G := by
  have all : ∀ T a, F a T = G a T := by
    intro T
    induction T using Nat.strong_induction_on with
    | h T smaller =>
      have inner : ∀ k : ℕ, ∀ a, (rank a).val = k → F a T = G a T := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k earlier =>
          intro a ha
          have agree : ∀ b c, cost b a = some c → c ≤ T → F b (T-c) = G b (T-c) := by
            intro b c e p
            rcases decrease cost rank up e p with lt | ⟨eq,lt⟩
            · exact smaller _ lt b
            · rw [eq]
              exact earlier _ (lt.trans_eq ha) b rfl
          exact le_antisymm (local_le cost hf hg a T agree)
            (local_le cost hg hf a T (fun b c e p => (agree b c e p).symm))
      exact fun a => inner _ a rfl
  exact funext fun a => funext fun T => all T a

omit [Nonempty V] in
theorem unique_solution (up : Ranked cost rank) : ∃! F, Solves cost F :=
  ⟨Ba cost, recurrence cost rank up, fun _ hf =>
    unique cost rank up hf (recurrence cost rank up)⟩

end P2A.BudgetWalk
