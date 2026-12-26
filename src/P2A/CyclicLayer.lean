import P2A.DelayCycles
import P2A.StackRecovery
import P2A.LiteralRecovery

/-! Stack layers on surviving walks and their identification on cyclic components. -/
namespace P2A.CyclicLayer
open P2A.Core
open scoped Classical

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth)

/-- Equality of the first n rows, counted from the output end. -/
def Prefix (n : ℕ) (s r : Cascade.Stack f t) : Prop :=
  ∀ i : Fin t.val, i.val < n → s i = r i

theorem feed_eq {n : ℕ} {s r : Cascade.Stack f t} (h : Prefix f t n s r) (y : A)
    (k : ℕ) (hk : k ≤ t.val) (hn : k ≤ n) :
    Cascade.feed f t s y k hk = Cascade.feed f t r y k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin t.val := ⟨k, hk⟩
    rw [Cascade.feed_succ f t s y i, Cascade.feed_succ f t r y i,
      h i hn, ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hn)]

theorem prefix_step {n : ℕ} {s r : Cascade.Stack f t} (h : Prefix f t n s r) (y : A) :
    Prefix f t n ((Cascade.machine f t).step s y) ((Cascade.machine f t).step r y) := by
  intro i hi
  rw [Cascade.step_row, Cascade.step_row, h i hi, feed_eq f t h y _ _ hi.le]

theorem exists_diff (q : Pair (Cascade.Stack f t)) :
    ∃ i : ℕ, ∃ hi : i < t.val, q.val.1 ⟨i, hi⟩ ≠ q.val.2 ⟨i, hi⟩ := by
  by_contra hn
  apply q.property
  funext i
  by_contra h
  exact hn ⟨i.val, i.isLt, h⟩

/-- First differing row in zero-based stack indices. -/
noncomputable def first (q : Pair (Cascade.Stack f t)) : Fin t.val :=
  ⟨Nat.find (exists_diff f t q), (Nat.find_spec (exists_diff f t q)).choose⟩

theorem first_diff (q : Pair (Cascade.Stack f t)) :
    q.val.1 (first f t q) ≠ q.val.2 (first f t q) :=
  (Nat.find_spec (exists_diff f t q)).choose_spec

theorem prefix_iff (q : Pair (Cascade.Stack f t)) (n : ℕ) :
    Prefix f t n q.val.1 q.val.2 ↔ n ≤ (first f t q).val := by
  constructor
  · intro h
    exact le_of_not_gt fun e => first_diff f t q (h _ e)
  · intro h i hi
    by_contra e
    have b : (first f t q).val ≤ i.val :=
      Nat.find_min' (exists_diff f t q) ⟨i.isLt, e⟩
    exact (not_lt_of_ge (h.trans b)) hi

/-- Row i in zero-based numbering gives layer t−i. -/
noncomputable def layer (q : Pair (Cascade.Stack f t)) : Layer t :=
  ⟨t.val - (first f t q).val, Nat.sub_pos_of_lt (first f t q).isLt, Nat.sub_le _ _⟩

theorem layer_le_iff (q : Pair (Cascade.Stack f t)) (j : ℕ) :
    (layer f t q).val ≤ j ↔ Prefix f t (t.val-j) q.val.1 q.val.2 := by
  rw [prefix_iff]
  change t.val - (first f t q).val ≤ j ↔ _
  omega

section StackGraph
variable [DecidableEq (Cascade.Stack f t)]

theorem prefix_walk {q r : Pair (Cascade.Stack f t)} {n b : ℕ}
    (w : (Cascade.machine f t).pairGraph.Walk q r n)
    (h : Prefix f t b q.val.1 q.val.2) :
    Prefix f t b r.val.1 r.val.2 := by
  induction w with
  | nil => exact h
  | cons e _ ih => exact ih (prefix_step f t h e.val.2)

theorem layer_walk {q r : Pair (Cascade.Stack f t)} {n : ℕ}
    (w : (Cascade.machine f t).pairGraph.Walk q r n) :
    (layer f t r).val ≤ (layer f t q).val :=
  (layer_le_iff f t r _).mpr
    (prefix_walk f t w ((layer_le_iff f t q _).mp le_rfl))

theorem layer_component {D : Set (Pair (Cascade.Stack f t))}
    (hD : (Cascade.machine f t).pairGraph.isSCC D)
    {q r : Pair (Cascade.Stack f t)} (hq : q ∈ D) (hr : r ∈ D) :
    (layer f t q).val = (layer f t r).val := by
  rw [DelayCycles.component_at hD hq] at hr
  obtain ⟨⟨_, ⟨w⟩⟩, _, ⟨v⟩⟩ := hr
  exact le_antisymm (layer_walk f t v) (layer_walk f t w)

end StackGraph

variable (ht : 0 < t.val)

include ht in
theorem project_prefix {j : ℕ} {s r : f.Boundary t}
    (e : Merger.p f t j s = Merger.p f t j r) :
    Prefix f t (t.val-j) (Cascade.R f t s) (Cascade.R f t r) := by
  intro i hi
  funext k
  unfold Cascade.R
  rw [Merger.equal_later f t ht (show j ≤ t.val - (i.val+1) by omega) s r e]

theorem projected_head {j : ℕ} {s r : f.Boundary t}
    (h : Prefix f t (t.val-j) (Cascade.R f t s) (Cascade.R f t r))
    (hz : 0 < f.span * (t.val-j)) :
    Merger.p f t j s ⟨0, hz⟩ = Merger.p f t j r ⟨0, hz⟩ := by
  have hj : j < t.val := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (by omega : t.val ≤ j), Nat.mul_zero] at hz
    omega
  let i : Fin t.val := ⟨t.val-j-1, by omega⟩
  have hi : i.val < t.val - j := by dsimp [i]; omega
  have e : t.val - (i.val+1) = j := by dsimp [i]; omega
  have aux (b : Fin t.val) (hb : b.val < t.val-j) (he : t.val - (b.val+1) = j) :
      Merger.p f t j s ⟨0, hz⟩ = Merger.p f t j r ⟨0, hz⟩ := by
    clear e hi i
    subst j
    exact congrFun (h b hb) ⟨0, f.positive⟩
  exact aux i hi e

include ht in
/-- After l labels the first l positions of the shortened boundary agree,
up to its full length. The projected prefix remains equal as well. -/
theorem overwrite {j : ℕ} {s r : f.Boundary t}
    (h : Prefix f t (t.val-j) (Cascade.R f t s) (Cascade.R f t r)) (l : List A) :
    let x := l.foldl (Iterate.scan f t ht).step s
    let z := l.foldl (Iterate.scan f t ht).step r
    Prefix f t (t.val-j) (Cascade.R f t x) (Cascade.R f t z) ∧
      ∀ k : Fin (f.span * (t.val-j)), k.val < l.length →
        Merger.p f t j x k = Merger.p f t j z k := by
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨h, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
  | append_singleton l y ih =>
    let x := l.foldl (Iterate.scan f t ht).step s
    let z := l.foldl (Iterate.scan f t ht).step r
    have h' : Prefix f t (t.val-j)
        (Cascade.R f t ((Iterate.scan f t ht).step x y))
        (Cascade.R f t ((Iterate.scan f t ht).step z y)) := by
      rw [Cascade.R_step f t ht, Cascade.R_step f t ht]
      exact prefix_step f t ih.1 y
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    refine ⟨h', ?_⟩
    rintro ⟨k, hk⟩ he
    cases k with
    | zero => exact projected_head f t h' hk
    | succ k =>
      have hj : j < t.val := by
        by_contra hn
        rw [Nat.sub_eq_zero_of_le (by omega : t.val ≤ j), Nat.mul_zero] at hk
        omega
      rw [Merger.p_step f t ht j hj, Merger.p_step f t ht j hj,
        Iterate.update, Iterate.update, if_neg (Nat.succ_ne_zero k), if_neg (Nat.succ_ne_zero k)]
      exact ih.2 ⟨k, by omega⟩ (Nat.lt_of_succ_lt_succ he)

variable [DecidableEq (f.Boundary t)]

/-- For a positive return, the length of one lap need not cover the boundary. -/
theorem prefix_iff_p {p : Pair (f.Boundary t)}
    (hp : DelayCycles.Loop (Iterate.scan f t ht) p) (j : ℕ) :
    Prefix f t (t.val-j) (Cascade.R f t p.val.1) (Cascade.R f t p.val.2) ↔
      Merger.p f t j p.val.1 = Merger.p f t j p.val.2 := by
  refine ⟨?_, project_prefix f t ht⟩
  intro h
  obtain ⟨v, hv, e⟩ := (DelayCycles.loop_iff _ p).mp hp
  let n := f.span * (t.val-j)
  have re : DelayCycles.act (Iterate.scan f t ht) (DelayCycles.laps v n) p.val = p.val := by
    rw [DelayCycles.act_laps, Function.iterate_fixed e]
  funext k
  have old := (overwrite f t ht h (DelayCycles.laps v n)).2 k
    (k.isLt.trans_le (DelayCycles.laps_long hv n))
  change Merger.p f t j (DelayCycles.act (Iterate.scan f t ht) (DelayCycles.laps v n) p.val).1 k =
    Merger.p f t j (DelayCycles.act (Iterate.scan f t ht) (DelayCycles.laps v n) p.val).2 k at old
  rw [re] at old
  exact old

theorem projected_ne {p : Pair (f.Boundary t)}
    (hp : DelayCycles.Loop (Iterate.scan f t ht) p) :
    Cascade.R f t p.val.1 ≠ Cascade.R f t p.val.2 := by
  intro h
  apply p.property
  exact (Merger.p_zero_iff f t _ _).mp
    ((prefix_iff_p f t ht hp 0).mp (fun i _ => congrFun h i))

theorem layer_project {p : Pair (f.Boundary t)}
    (hp : DelayCycles.Loop (Iterate.scan f t ht) p)
    {q : Pair (Cascade.Stack f t)} (hq : DelayCycles.Projects (Cascade.R f t) p q) :
    (layer f t q).val = (Merger.layer f t p).val := by
  have le (j : ℕ) : (layer f t q).val ≤ j ↔ (Merger.layer f t p).val ≤ j := by
    rw [layer_le_iff, Merger.layer_le_iff f t ht]
    unfold DelayCycles.Projects at hq
    rw [← hq]
    exact prefix_iff_p f t ht hp j
  exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)

/-- Any split of a positive closed walk, including either endpoint. -/
theorem at_phase {x p : Pair (f.Boundary t)} {a b : ℕ}
    (u : (Iterate.scan f t ht).pairGraph.Walk x p a)
    (v : (Iterate.scan f t ht).pairGraph.Walk p x b) (h : 0 < a+b) :
    ∃ hn : Cascade.R f t p.val.1 ≠ Cascade.R f t p.val.2,
      (layer f t ⟨(Cascade.R f t p.val.1, Cascade.R f t p.val.2), hn⟩).val =
        (Merger.layer f t p).val := by
  have hp : DelayCycles.Loop (Iterate.scan f t ht) p := by
    have e := DelayCycles.join_walk v u
    exact ⟨a+b-1, by rwa [Nat.sub_add_cancel h]⟩
  exact ⟨projected_ne f t ht hp, layer_project f t ht hp rfl⟩

theorem literal_component {C : Set (Pair (f.Boundary t))}
    (hC : (Iterate.scan f t ht).pairGraph.isSCC C)
    {p r : Pair (f.Boundary t)} (hp : p ∈ C) (hr : r ∈ C) :
    (Merger.layer f t p).val = (Merger.layer f t r).val := by
  rw [DelayCycles.component_at hC hp] at hr
  obtain ⟨⟨_, ⟨w⟩⟩, _, ⟨v⟩⟩ := hr
  exact le_antisymm (Merger.layer_walk f t ht v) (Merger.layer_walk f t ht w)

theorem image_cyclic [DecidableEq (Cascade.Stack f t)] {C : Set (Pair (f.Boundary t))}
    (hC : (Iterate.scan f t ht).pairGraph.cyclic C) :
    (Cascade.machine f t).pairGraph.cyclic (DelayCycles.image (Cascade.R f t) C) :=
  DelayCycles.image_cyclic (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) hC

/-- The two members may be chosen independently in corresponding classes. -/
theorem image_layer {C : Set (Pair (f.Boundary t))}
    (hC : (Iterate.scan f t ht).pairGraph.cyclic C)
    {p : Pair (f.Boundary t)} (hp : p ∈ C)
    {q : Pair (Cascade.Stack f t)} (hq : q ∈ DelayCycles.image (Cascade.R f t) C) :
    (layer f t q).val = (Merger.layer f t p).val := by
  obtain ⟨r, hr, er⟩ := hq
  exact (layer_project f t ht (DelayCycles.loop_of_mem _ hC hr) er).trans
    (literal_component f t ht hC.1 hr hp)

end P2A.CyclicLayer
