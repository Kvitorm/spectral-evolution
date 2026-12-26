import P2A.Core

/-! Positive iterates and their right-to-left scans on the full declared context. -/
namespace P2A.Iterate
open P2A.Core

universe u
variable {A : Type u} [Fintype A] (f : Rule A)

/-- The old right context for a site at offset a in the larger window. -/
def block (k a : ℕ) (ha : a ≤ f.span) (s : f.Boundary ⟨k+1⟩) :
    f.Boundary ⟨k⟩ :=
  fun j => s ⟨a + j.val, by
    change a + j.val < f.span * (k+1)
    rw [Nat.mul_succ]
    have hj : j.val < f.span * k := j.isLt
    omega⟩

/-- Compose at the origin. Each input to the final right context is computed
strictly inside s, independently of the variable at the origin. -/
def action : (k : ℕ) → f.Boundary ⟨k⟩ → Equiv.Perm A
  | 0, _ => Equiv.refl A
  | k+1, s =>
      (action k (block f k 0 (Nat.zero_le _) s)).trans
        (f.perm fun j => action k (block f k (j.val + 1) j.isLt s) (s ⟨j.val, by
          change j.val < f.span * (k+1)
          rw [Nat.mul_succ]
          omega⟩))

/-- Positive depth is required only when packaging a Core rule. -/
def rule (t : Depth) (ht : 0 < t.val) : Rule A where
  alphabet := f.alphabet
  span := f.span * t.val
  positive := Nat.mul_pos f.positive ht
  perm := action f t.val

theorem span (t : Depth) (ht : 0 < t.val) :
    (rule f t ht).span = f.span * t.val := rfl

theorem left_bijective (t : Depth) (ht : 0 < t.val) (s : f.Boundary t) :
    Function.Bijective ((rule f t ht).perm s) :=
  ((rule f t ht).perm s).bijective

theorem action_one (s : f.Boundary ⟨1⟩) (a : A) :
    action f 1 s a = f.perm (fun j => s ⟨j.val, by
      change j.val < f.span * 1
      rw [Nat.mul_one]
      exact j.isLt⟩) a := rfl

/-- Sample a right context from a ray, starting immediately after i. -/
def window (k : ℕ) (x : ℕ → A) (i : ℕ) : f.Boundary ⟨k⟩ :=
  fun j => x (i + j.val + 1)

/-- The spacetime recurrence suffices, even when samples repeat. -/
theorem realize (x : ℕ → ℕ → A)
    (step : ∀ k i, x (k+1) i = f.perm (fun j => x k (i + j.val + 1)) (x k i))
    (k i : ℕ) : action f k (window f k (x 0) i) (x 0 i) = x k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [action, Equiv.trans_apply, step k i]
    have cut (a : ℕ) (ha : a ≤ f.span) :
        block f k a ha (window f (k+1) (x 0) i) = window f k (x 0) (i + a) := by
      funext j
      simp only [block, window, Nat.add_assoc]
    refine congrArg₂ (fun s a => f.perm s a) ?_ ?_
    · funext j
      rw [cut, ← Nat.add_assoc]
      exact ih (i + j.val + 1)
    · rw [cut, Nat.add_zero]
      exact ih i

theorem onLine (t : Depth) (ht : 0 < t.val) :
    (rule f t ht).onLine = f.lineAt t := by
  funext x i
  let X : ℕ → ℕ → A := fun k a => (f.onLine^[k] x) (i + a)
  have step (k a : ℕ) :
      X (k+1) a = f.perm (fun j => X k (a + j.val + 1)) (X k a) := by
    simp only [X, Function.iterate_succ_apply', Rule.onLine, Nat.cast_add,
      Nat.cast_one, add_assoc]
  have hw : window f t.val (X 0) 0 =
      fun j => x (i + (j.val : ℤ) + 1) := by
    funext j
    change x (i + ((0 + j.val + 1 : ℕ) : ℤ)) = _
    simp only [Nat.zero_add, Nat.cast_add, Nat.cast_one, add_assoc]
  have h := realize f X step t.val 0
  rw [hw] at h
  simpa only [X, Nat.cast_zero, add_zero, Rule.onLine, rule, Rule.lineAt] using h

/-- Periodic sampling reduces each offset, without an injectivity condition. -/
theorem onRing (t : Depth) (ht : 0 < t.val) (n : Width) :
    (rule f t ht).onRing n = f.ringAt n t := by
  funext x i
  let X : ℕ → ℕ → A := fun k a =>
    ((f.onRing n)^[k] x) ⟨a % n.val, Nat.mod_lt _ n.pos⟩
  have step (k a : ℕ) :
      X (k+1) a = f.perm (fun j => X k (a + j.val + 1)) (X k a) := by
    simp only [X, Function.iterate_succ_apply', Rule.onRing, Nat.add_assoc,
      Nat.mod_add_mod]
  simpa only [X, window, Nat.mod_eq_of_lt i.isLt, Fin.eta, Rule.onRing, rule,
    Rule.ringAt] using realize f X step t.val i.val

/-- The inverse symbol is characterized at every independent right context. -/
theorem recover (t : Depth) (ht : 0 < t.val) (s : f.Boundary t) (y a : A) :
    (rule f t ht).insert s y = a ↔ (rule f t ht).perm s a = y :=
  (Equiv.symm_apply_eq _).trans eq_comm

theorem unique_left (t : Depth) (ht : 0 < t.val) (s : f.Boundary t) (y : A) :
    ∃! a, (rule f t ht).perm s a = y := by
  exact ⟨(rule f t ht).insert s y, (recover f t ht s y _).mp rfl,
    fun a ha => ((recover f t ht s y a).mpr ha).symm⟩

def scan (t : Depth) (ht : 0 < t.val) : Machine (f.Boundary t) A :=
  (rule f t ht).inverseScan

theorem update (t : Depth) (ht : 0 < t.val) (s : f.Boundary t) (y : A)
    (j : Fin (f.span * t.val)) :
    (scan f t ht).step s y j =
      if j.val = 0 then (action f t.val s).symm y
      else s ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := rfl

/-- After reading site i+1 the new context is exactly the one at i. -/
theorem scan_window (t : Depth) (ht : 0 < t.val) (x : ℕ → A) (i : ℕ) :
    (scan f t ht).step (window f t.val x (i+1))
      ((rule f t ht).perm (window f t.val x (i+1)) (x (i+1))) =
      window f t.val x i := by
  funext j
  rw [update]
  split
  · rename_i h
    change (action f t.val _).symm (action f t.val _ (x (i+1))) = _
    rw [Equiv.symm_apply_apply]
    simp only [window, h, Nat.add_zero]
  · simp only [window]
    congr 1
    omega

/-- A scan on the line moves the right boundary one site left. -/
theorem scan_line (t : Depth) (ht : 0 < t.val) (x : Line A) (i : ℤ) :
    (scan f t ht).step (fun j => x (i + j.val + 1)) (f.lineAt t x i) =
      fun j => x (i + j.val) := by
  rw [← onLine f t ht]
  funext j
  rw [update]
  split
  · rename_i h
    simp only [Rule.onLine, rule, Equiv.symm_apply_apply, h, Nat.cast_zero, add_zero]
  · simp only
    congr 1
    omega

/-- The natural site index is reduced only at lookup. In particular i = n−1
reads site zero and returns the context at n−1. -/
theorem scan_ring (t : Depth) (ht : 0 < t.val) (n : Width) (x : RingConfig A n)
    (i : ℕ) :
    (scan f t ht).step (window f t.val
      (fun a => x ⟨a % n.val, Nat.mod_lt _ n.pos⟩) (i+1))
      (f.ringAt n t x ⟨(i+1) % n.val, Nat.mod_lt _ n.pos⟩) =
      window f t.val (fun a => x ⟨a % n.val, Nat.mod_lt _ n.pos⟩) i := by
  rw [← onRing f t ht n]
  have h := scan_window f t ht (fun a => x ⟨a % n.val, Nat.mod_lt _ n.pos⟩) i
  have hw : window f t.val (fun a => x ⟨a % n.val, Nat.mod_lt _ n.pos⟩) (i+1) =
      fun j => x ⟨((i+1) % n.val + j.val + 1) % n.val, Nat.mod_lt _ n.pos⟩ := by
    funext j
    simp only [window, Nat.add_assoc, Nat.mod_add_mod]
  rw [hw] at h ⊢
  exact h

/-- The literal pair graph uses the Core edge subtype, one label for both
ordered tracks and no edge for a merger. -/
abbrev Q (t : Depth) (ht : 0 < t.val) [DecidableEq (f.Boundary t)] :=
  (scan f t ht).pairGraph

theorem ordered (t : Depth) (ht : 0 < t.val) [DecidableEq (f.Boundary t)]
    (e : (scan f t ht).Edge) :
    (Q f t ht).src e = e.val.1 ∧
    ((Q f t ht).dst e).val =
      ((scan f t ht).step e.val.1.val.1 e.val.2,
       (scan f t ht).step e.val.1.val.2 e.val.2) := ⟨rfl, rfl⟩

theorem edge_iff (t : Depth) (ht : 0 < t.val) (p : Pair (f.Boundary t)) (y : A) :
    (∃ e : (scan f t ht).Edge, e.val = (p, y)) ↔
      (scan f t ht).step p.val.1 y ≠ (scan f t ht).step p.val.2 y := by
  constructor
  · rintro ⟨⟨e, he⟩, h⟩
    change e = (p, y) at h
    subst e
    exact he
  · exact fun h => ⟨⟨(p, y), h⟩, rfl⟩

/-- The same local table works on the entire line and at every indexed width.
The two inverse clauses quantify over *all* contexts of the declared span. -/
theorem D (t : Depth) (ht : 0 < t.val) :
    ∃ g : Rule A, g.span = f.span * t.val ∧
      g.onLine = f.lineAt t ∧ (∀ n : Width, g.onRing n = f.ringAt n t) ∧
      (∀ s, Function.Bijective (g.perm s)) ∧
      (∀ s y, ∃! a, g.perm s a = y) ∧
      (∀ s y (j : Fin g.span), g.inverseScan.step s y j =
        if j.val = 0 then (g.perm s).symm y
        else s ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) :=
  ⟨rule f t ht, span f t ht, onLine f t ht, onRing f t ht,
    left_bijective f t ht, unique_left f t ht, update f t ht⟩

end P2A.Iterate
