import P2A.IntervalLift
import P2A.CyclicLayer

/-! Forget the last row on the top layers of two consecutive cascade pair graphs.
The source and target are direct induced graphs, each with the original edge names. -/
namespace P2A.TopRestriction
open P2A.Core P2A.Cascade

universe u
variable {A : Type u} [Fintype A] (f : Rule A)

section Top
variable (t : Depth) (ht : 0 < t.val)

/-- The two one-step boundaries at the output end differ. -/
def top : Set (Pair (Stack f t)) :=
  {q | q.val.1 ⟨0, ht⟩ ≠ q.val.2 ⟨0, ht⟩}

/-- With a zero-based first difference the largest layer is precisely the top. -/
theorem mem_iff_layer (q : Pair (Stack f t)) :
    q ∈ top f t ht ↔ (CyclicLayer.layer f t q).val = t.val := by
  change q.val.1 ⟨0, ht⟩ ≠ q.val.2 ⟨0, ht⟩ ↔
    t.val - (CyclicLayer.first f t q).val = t.val
  constructor
  · intro h
    have z : (CyclicLayer.first f t q).val = 0 := by
      by_contra nz
      have p := (CyclicLayer.prefix_iff f t q 1).mpr (by omega)
      exact h (p ⟨0, ht⟩ (Nat.zero_lt_succ _))
    rw [z, Nat.sub_zero]
  · intro h
    have z : CyclicLayer.first f t q = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
    have d := CyclicLayer.first_diff f t q
    rw [z] at d
    exact d

variable [DecidableEq A]

instance topDec : DecidablePred (· ∈ top f t ht) := by
  intro q
  change Decidable (q.val.1 ⟨0, ht⟩ ≠ q.val.2 ⟨0, ht⟩)
  infer_instance

abbrev Name := {e : (machine f t).Edge //
  (machine f t).pairGraph.src e ∈ top f t ht ∧
  (machine f t).pairGraph.dst e ∈ top f t ht}

abbrev graph := (machine f t).pairGraph.induced (top f t ht)

end Top

variable (j : Depth) (hj : 0 < j.val)

def up : Depth := ⟨j.val + 1⟩

theorem positive : 0 < (up j).val := Nat.succ_pos _

theorem fits : 0 + j.val ≤ (up j).val := by simp [up]

/-- The interval domain allows the first difference anywhere except the last row. -/
abbrev retained := IntervalLift.kept f (up j) j 0 (fits j)

include hj in
theorem mem_retained {q : Pair (Stack f (up j))}
    (hq : q ∈ top f (up j) (positive j)) : q ∈ retained f j := by
  refine ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), ?_⟩
  exact fun e => hq (congrFun e ⟨0, hj⟩)

variable [DecidableEq A]

/-- Exact pullback on the retained domain. A bottom-only difference is outside it. -/
theorem pullback (x : retained f j) :
    x.val ∈ top f (up j) (positive j) ↔
      IntervalLift.vertex f (up j) j 0 (fits j) x ∈ top f j hj :=
  (IntervalLift.first_row f (up j) j 0 (fits j) hj x).symm

def asRetained (x : top f (up j) (positive j)) : retained f j :=
  ⟨x.val, mem_retained f j hj x.property⟩

def vertex (x : top f (up j) (positive j)) : top f j hj :=
  ⟨IntervalLift.vertex f (up j) j 0 (fits j) (asRetained f j hj x),
    (pullback f j hj _).mp x.property⟩

/-- Each retained row has its original index on both tracks. -/
theorem vertex_rows (x : top f (up j) (positive j)) (i : Fin j.val) :
    (vertex f j hj x).val.val.1 i = x.val.val.1 i.castSucc ∧
    (vertex f j hj x).val.val.2 i = x.val.val.2 i.castSucc := by
  have hi : IntervalLift.index (up j) j 0 (fits j) i = i.castSucc :=
    Fin.ext (Nat.zero_add _)
  exact ⟨congrArg x.val.val.1 hi, congrArg x.val.val.2 hi⟩

/-- Either track may be extended with any prescribed last boundary. -/
theorem onto_with_bottom (y : top f j hj) (b c : Fin f.span → A) :
    ∃ x : top f (up j) (positive j), vertex f j hj x = y ∧
      x.val.val.1 ⟨j.val, Nat.lt_succ_self _⟩ = b ∧
      x.val.val.2 ⟨j.val, Nat.lt_succ_self _⟩ = c := by
  let B : Stack f (up j) := fun _ => b
  let C : Stack f (up j) := fun _ => c
  let s := IntervalLift.extend f (up j) j 0 B y.val.val.1
  let v := IntervalLift.extend f (up j) j 0 C y.val.val.2
  have keep : IntervalLift.Keep f (up j) j 0 (fits j) s v :=
    IntervalLift.keep_extend f (up j) j 0 (fits j) (b := B) (c := C)
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) y.val.property
  have ne : s ≠ v := fun e =>
    keep.2 (congrArg (IntervalLift.cut f (up j) j 0 (fits j)) e)
  let q : retained f j := ⟨⟨(s,v),ne⟩,keep⟩
  have proj : IntervalLift.vertex f (up j) j 0 (fits j) q = y.val :=
    Subtype.ext (Prod.ext (IntervalLift.cut_extend f (up j) j 0 (fits j) B _)
      (IntervalLift.cut_extend f (up j) j 0 (fits j) C _))
  have hx := (pullback f j hj q).mpr (by rw [proj]; exact y.property)
  refine ⟨⟨q.val,hx⟩, Subtype.ext proj, ?_, ?_⟩
  · change s ⟨j.val, Nat.lt_succ_self _⟩ = b
    simp [s, IntervalLift.extend, B]
  · change v ⟨j.val, Nat.lt_succ_self _⟩ = c
    simp [v, IntervalLift.extend, C]

theorem onto : Function.Surjective (vertex f j hj) := by
  intro y
  obtain ⟨b⟩ := f.inverseScan.states
  obtain ⟨x,hx,_⟩ := onto_with_bottom f j hj y b b
  exact ⟨x,hx⟩

/-- Change the endpoint certificates, retaining the original edge name. -/
def asInterval (e : Name f (up j) (positive j)) :
    IntervalLift.Name f (up j) j 0 (fits j) :=
  ⟨e.val, mem_retained f j hj e.property.1, mem_retained f j hj e.property.2⟩

def edge (e : Name f (up j) (positive j)) : Name f j hj := by
  let a := asInterval f j hj e
  refine ⟨IntervalLift.edge f (up j) j 0 (fits j) a, ?_, ?_⟩
  · rw [← IntervalLift.source]
    exact (pullback f j hj _).mp e.property.1
  · rw [← IntervalLift.target]
    exact (pullback f j hj _).mp e.property.2

theorem source (e : Name f (up j) (positive j)) :
    vertex f j hj ((graph f (up j) (positive j)).src e) =
      (graph f j hj).src (edge f j hj e) := rfl

theorem target (e : Name f (up j) (positive j)) :
    vertex f j hj ((graph f (up j) (positive j)).dst e) =
      (graph f j hj).dst (edge f j hj e) :=
  Subtype.ext (IntervalLift.target f (up j) j 0 (fits j) (asInterval f j hj e))

theorem edge_label (e : Name f (up j) (positive j)) :
    (machine f j).label (edge f j hj e).val = (machine f (up j)).label e.val :=
  IntervalLift.lift_label f (up j) j 0 (fits j) (asInterval f j hj e)

/-- Lift in the interval graph first. Pullback at the destination then certifies
the edge for the direct induced graph. Uniqueness descends to the raw name. -/
theorem outgoing (x : top f (up j) (positive j)) (d : Name f j hj)
    (hs : (graph f j hj).src d = vertex f j hj x) :
    ∃! e, (graph f (up j) (positive j)).src e = x ∧ edge f j hj e = d := by
  obtain ⟨a, ⟨ha, hd⟩, uniq⟩ := IntervalLift.outgoing f (up j) j 0 (fits j)
    (asRetained f j hj x) d.val (congrArg Subtype.val hs)
  have fromX : (machine f (up j)).pairGraph.src a.val = x.val := congrArg Subtype.val ha
  have srcTop : (machine f (up j)).pairGraph.src a.val ∈ top f (up j) (positive j) := by
    rw [fromX]
    exact x.property
  have dstTop : (machine f (up j)).pairGraph.dst a.val ∈ top f (up j) (positive j) := by
    apply (pullback f j hj ((IntervalLift.restricted f (up j) j 0 (fits j)).dst a)).mpr
    rw [IntervalLift.target, hd]
    exact d.property.2
  refine ⟨⟨a.val,srcTop,dstTop⟩, ⟨Subtype.ext fromX, Subtype.ext hd⟩, ?_⟩
  rintro e ⟨he, he'⟩
  have rawSrc := congrArg Subtype.val he
  have rawEdge := congrArg Subtype.val he'
  have eq := uniq (asInterval f j hj e) ⟨Subtype.ext rawSrc, rawEdge⟩
  have rawEq := congrArg Subtype.val eq
  exact Subtype.ext rawEq

/-- Drop the bottom row of both tracks, from top layer to top layer. -/
def lift : (graph f (up j) (positive j)).Lift (graph f j hj) where
  vertex := vertex f j hj
  edge := edge f j hj
  source := source f j hj
  target := target f j hj
  onto := onto f j hj
  outgoing := outgoing f j hj

/-- The map on the full set of outgoing names at a fixed source. -/
def onOutgoing (x : top f (up j) (positive j)) :
    {e // (graph f (up j) (positive j)).src e = x} →
      {d // (graph f j hj).src d = vertex f j hj x} :=
  fun e => ⟨edge f j hj e.val,
    (source f j hj e.val).symm.trans (congrArg (vertex f j hj) e.property)⟩

theorem bijective (x : top f (up j) (positive j)) :
    Function.Bijective (onOutgoing f j hj x) := by
  constructor
  · intro a b h
    obtain ⟨e, _, uniq⟩ := outgoing f j hj x (onOutgoing f j hj x b).val
      (onOutgoing f j hj x b).property
    exact Subtype.ext ((uniq a.val ⟨a.property, congrArg Subtype.val h⟩).trans
      (uniq b.val ⟨b.property, rfl⟩).symm)
  · intro d
    obtain ⟨e, ⟨hs, he⟩, _⟩ := outgoing f j hj x d.val d.property
    exact ⟨⟨e, hs⟩, Subtype.ext he⟩

end P2A.TopRestriction
