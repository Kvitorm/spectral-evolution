import P2A.Cascade

/-! Restriction of a cascade pair graph to an interval of possible
first differences. Row numbers start at zero, from the output end. -/
namespace P2A.IntervalLift
open P2A.Core P2A.Cascade

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t r : Depth) (i : ℕ)
    (h : i + r.val ≤ t.val)

/-- Row j of the small stack is row i+j of the large stack. -/
def index (j : Fin r.val) : Fin t.val := ⟨i + j.val, by omega⟩

def cut (s : Stack f t) : Stack f r := fun j => s (index t r i h j)

def Prefix (s u : Stack f t) : Prop :=
  ∀ j : Fin t.val, j.val < i → s j = u j

def Keep (s u : Stack f t) : Prop :=
  Prefix f t i s u ∧ cut f t r i h s ≠ cut f t r i h u

theorem keep_iff (s u : Stack f t) :
    Keep f t r i h s u ↔ Prefix f t i s u ∧
      ∃ j : Fin t.val, i ≤ j.val ∧ j.val < i + r.val ∧ s j ≠ u j := by
  unfold Keep
  apply and_congr_right
  intro _
  constructor
  · intro ne
    obtain ⟨j,d⟩ := Function.ne_iff.mp ne
    exact ⟨index t r i h j, Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _, d⟩
  · rintro ⟨j,lo,hi,d⟩ eq
    let a : Fin r.val := ⟨j.val - i, by omega⟩
    have e : index t r i h a = j := Fin.ext (Nat.add_sub_of_le lo)
    have v := congrFun eq a
    unfold cut at v
    rw [e] at v
    exact d v

/-- Permutation of labels after crossing k rows of a fixed source. -/
def feedPerm (s : Stack f t) : (k : ℕ) → k ≤ t.val → Equiv.Perm A
  | 0, _ => Equiv.refl A
  | k+1, hk => (feedPerm s k (Nat.le_of_succ_le hk)).trans (f.perm (s ⟨k,hk⟩)).symm

theorem feedPerm_apply (s : Stack f t) (a : A) (k : ℕ) (hk : k ≤ t.val) :
    feedPerm f t s k hk a = feed f t s a k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f.insert (s ⟨k,hk⟩) (feedPerm f t s k (Nat.le_of_succ_le hk) a) =
      f.insert (s ⟨k,hk⟩) (feed f t s a k (Nat.le_of_succ_le hk))
    rw [ih]

theorem prefix_feed {s u : Stack f t} (p : Prefix f t i s u) (a : A)
    (k : ℕ) (hk : k ≤ t.val) (ki : k ≤ i) :
    feed f t s a k hk = feed f t u a k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [feed, feed, p ⟨k,hk⟩ ki, ih _ (Nat.le_of_succ_le ki)]

theorem prefix_step {s u : Stack f t} (p : Prefix f t i s u) (a : A) :
    Prefix f t i ((machine f t).step s a) ((machine f t).step u a) := by
  intro j hj
  rw [step_row, step_row, p j hj, prefix_feed f t i p a _ _ hj.le]

/-- Feed through the retained rows with the shifted initial label. -/
theorem cut_feed (s : Stack f t) (a : A) (k : ℕ) (hk : k ≤ r.val) :
    feed f r (cut f t r i h s) (feed f t s a i (by omega)) k hk =
      feed f t s a (i+k) (by omega) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [feed, ih]
    rfl

theorem cut_step (s : Stack f t) (a : A) :
    cut f t r i h ((machine f t).step s a) =
      (machine f r).step (cut f t r i h s) (feed f t s a i (by omega)) := by
  funext j
  rw [step_row, cut_feed]
  rfl

/-- An arbitrary background supplies all rows outside the retained interval. -/
def extend (b : Stack f t) (x : Stack f r) : Stack f t :=
  fun j => if hj : i ≤ j.val ∧ j.val < i + r.val then
      x ⟨j.val - i, by omega⟩
    else b j

theorem cut_extend (b : Stack f t) (x : Stack f r) :
    cut f t r i h (extend f t r i b x) = x := by
  funext j
  unfold cut extend index
  rw [dif_pos (by dsimp; omega)]
  exact congrArg x (Fin.ext (by dsimp; omega))

theorem extend_prefix {b c : Stack f t} (p : Prefix f t i b c) (x y : Stack f r) :
    Prefix f t i (extend f t r i b x) (extend f t r i c y) := by
  intro j hj
  unfold extend
  rw [dif_neg (by omega), dif_neg (by omega), p j hj]

theorem keep_extend {b c : Stack f t} (p : Prefix f t i b c)
    {x y : Stack f r} (d : x ≠ y) :
    Keep f t r i h (extend f t r i b x) (extend f t r i c y) := by
  refine ⟨extend_prefix f t r i p x y, ?_⟩
  rw [cut_extend, cut_extend]
  exact d

def kept : Set (Pair (Stack f t)) :=
  {p | Keep f t r i h p.val.1 p.val.2}

def vertex (x : kept f t r i h) : Pair (Stack f r) :=
  ⟨(cut f t r i h x.val.val.1, cut f t r i h x.val.val.2), x.property.2⟩

theorem onto : Function.Surjective (vertex f t r i h) := by
  intro d
  obtain ⟨b⟩ := (machine f t).states
  have u := keep_extend f t r i h (b := b) (c := b) (fun _ _ => rfl) d.property
  let s := extend f t r i b d.val.1
  let v := extend f t r i b d.val.2
  have ne : s ≠ v := fun eq => u.2 (congrArg (cut f t r i h) eq)
  refine ⟨⟨⟨(s,v),ne⟩,u⟩, Subtype.ext (Prod.ext ?_ ?_)⟩ <;> exact cut_extend f t r i h b _

/-- The permutation at a retained source, evaluated using its first track. -/
def relabel (x : kept f t r i h) : Equiv.Perm A :=
  feedPerm f t x.val.val.1 i (by omega)

theorem label_left (x : kept f t r i h) (a : A) :
    relabel f t r i h x a = feed f t x.val.val.1 a i (by omega) :=
  feedPerm_apply f t _ _ _ _

theorem label_right (x : kept f t r i h) (a : A) :
    relabel f t r i h x a = feed f t x.val.val.2 a i (by omega) :=
  (label_left f t r i h x a).trans
    (prefix_feed f t i x.property.1 a i (by omega) le_rfl)

theorem transitions (x : kept f t r i h) (a : A) :
    cut f t r i h ((machine f t).step x.val.val.1 a) =
      (machine f r).step (vertex f t r i h x).val.1 (relabel f t r i h x a) ∧
    cut f t r i h ((machine f t).step x.val.val.2 a) =
      (machine f r).step (vertex f t r i h x).val.2 (relabel f t r i h x a) := by
  constructor
  · rw [label_left]
    exact cut_step f t r i h _ _
  · rw [label_right]
    exact cut_step f t r i h _ _

/-- This test also covers a full merger before an upstairs edge can be formed. -/
theorem survives (x : kept f t r i h) (a : A) :
    Keep f t r i h ((machine f t).step x.val.val.1 a) ((machine f t).step x.val.val.2 a) ↔
    (machine f r).step (vertex f t r i h x).val.1 (relabel f t r i h x a) ≠
    (machine f r).step (vertex f t r i h x).val.2 (relabel f t r i h x a) := by
  obtain ⟨p,q⟩ := transitions f t r i h x a
  unfold Keep
  rw [p,q]
  exact and_iff_right (prefix_step f t i x.property.1 a)

variable [DecidableEq A]

instance keptDec : DecidablePred (· ∈ kept f t r i h) := by
  intro p
  change Decidable (Prefix f t i p.val.1 p.val.2 ∧
    cut f t r i h p.val.1 ≠ cut f t r i h p.val.2)
  unfold Prefix
  infer_instance

/-- Exactly those named pair edges having both endpoints in the interval. -/
abbrev Name := {e : (machine f t).Edge //
    (machine f t).pairGraph.src e ∈ kept f t r i h ∧
    (machine f t).pairGraph.dst e ∈ kept f t r i h}

abbrev restricted := (machine f t).pairGraph.induced (kept f t r i h)

def edge (e : Name f t r i h) : (machine f r).Edge :=
  let x := (restricted f t r i h).src e
  ⟨(vertex f t r i h x, relabel f t r i h x e.val.val.2),
    (survives f t r i h x e.val.val.2).mp e.property.2⟩

theorem source (e : Name f t r i h) :
    vertex f t r i h ((restricted f t r i h).src e) =
      (machine f r).pairGraph.src (edge f t r i h e) := rfl

theorem target (e : Name f t r i h) :
    vertex f t r i h ((restricted f t r i h).dst e) =
      (machine f r).pairGraph.dst (edge f t r i h e) := by
  have p := transitions f t r i h ((restricted f t r i h).src e) e.val.val.2
  exact Subtype.ext (Prod.ext p.1 p.2)

theorem outgoing (x : kept f t r i h) (d : (machine f r).Edge)
    (hs : (machine f r).pairGraph.src d = vertex f t r i h x) :
    ∃! e, (restricted f t r i h).src e = x ∧ edge f t r i h e = d := by
  change d.val.1 = vertex f t r i h x at hs
  let a := (relabel f t r i h x).symm d.val.2
  have ha : relabel f t r i h x a = d.val.2 := Equiv.apply_symm_apply _ _
  have stay := (survives f t r i h x a).mpr (by rw [ha, ← hs]; exact d.property)
  have ne : (machine f t).step x.val.val.1 a ≠ (machine f t).step x.val.val.2 a :=
    fun eq => stay.2 (congrArg (cut f t r i h) eq)
  let e : (machine f t).Edge := ⟨(x.val,a),ne⟩
  let u : Name f t r i h := ⟨e,x.property,stay⟩
  refine ⟨u, ⟨rfl,Subtype.ext (Prod.ext hs.symm ha)⟩,?_⟩
  rintro v ⟨hv,hd⟩
  have b : relabel f t r i h ((restricted f t r i h).src v) v.val.val.2 = d.val.2 :=
    congrArg (fun e : (machine f r).Edge => e.val.2) hd
  rw [hv] at b
  have eq : v.val.val.2 = a := (relabel f t r i h x).injective (b.trans ha.symm)
  have first : v.val.val.1 = x.val := congrArg Subtype.val hv
  exact Subtype.ext (Subtype.ext (Prod.ext first eq))

/-- The interval lift. The construction even covers an empty retained
interval, where both pair graphs have no vertices. -/
def lift : (restricted f t r i h).Lift (machine f r).pairGraph where
  vertex := vertex f t r i h
  edge := edge f t r i h
  source := source f t r i h
  target := target f t r i h
  onto := onto f t r i h
  outgoing := outgoing f t r i h

/-- Reading the first retained row directly in the original stack.
This isolates the extra predicate used to restrict to the top layer. -/
theorem first_row (hr : 0 < r.val) (x : kept f t r i h) :
    ((lift f t r i h).vertex x).val.1 ⟨0,hr⟩ ≠
      ((lift f t r i h).vertex x).val.2 ⟨0,hr⟩ ↔
    x.val.val.1 ⟨i,by omega⟩ ≠ x.val.val.2 ⟨i,by omega⟩ := Iff.rfl

/-- The name of the projected edge carries the common incoming symbol. -/
theorem lift_label (e : Name f t r i h) :
    (machine f r).label ((lift f t r i h).edge e) =
      feed f t e.val.val.1.val.1 ((machine f t).label e.val) i (by omega) :=
  label_left f t r i h ((restricted f t r i h).src e) e.val.val.2

end P2A.IntervalLift
