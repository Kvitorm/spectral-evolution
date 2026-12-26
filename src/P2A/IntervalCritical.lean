import P2A.IntervalReach
import P2A.CriticalLift

/-!
# Internal radii and critical classes in a first-difference interval

The internal block is unchanged up to renaming vertices. Only the
critical-class comparison needs an equality of the two graph radii.
-/

namespace P2A.IntervalCritical

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open scoped Matrix.Norms.Operator

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ) (h : i + r.val ≤ t.val)

local notation "V" => Pair (Stack f t)
local notation "S" => kept f t r i h
local notation "G" => Machine.pairGraph (machine f t)
local notation "I" => restricted f t r i h
local notation "E" => IntervalReach.components f t r i h
local notation "Retained" => {C : Set V // Graph.isSCC G C ∧ ∃ x ∈ C, x ∈ S}
local notation "Selected" => {C : Set V // Critical G C ∧ ∃ x ∈ C, x ∈ S}

/-- An entrywise match up to vertex renaming preserves the internal radius.
The two principal blocks need not be cyclic or even nonempty. -/
theorem inside_congr {X Y U W : Type*}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq Y]
    (g : Graph X U) (k : Graph Y W) (c : Set X) (d : Set Y)
    (e : c ≃ d) (entries : ∀ x y : c, g.adj x.val y.val = k.adj (e x).val (e y).val) :
    inside g c = inside k d := by
  classical
  let M := BlockComparison.block g c
  let N := BlockComparison.block k d
  have powers (n : ℕ) (x y : c) : (M ^ n) x y = (N ^ n) (e x) (e y) := by
    induction n generalizing x y with
    | zero => simp only [pow_zero, Matrix.one_apply, e.injective.eq_iff]
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv e _ _ fun z => ?_
      exact congrArg₂ (· * ·) (ih x z) (entries z y)
  have tr (n : ℕ) : (M ^ n).trace = (N ^ n).trace :=
    Fintype.sum_equiv e (fun x => (M ^ n) x x) (fun y => (N ^ n) y y)
      (fun x => powers n x x)
  refine (TraceGrowth.trace_limsup M).symm.trans (Eq.trans ?_ (TraceGrowth.trace_limsup N))
  simp only [tr]

/-- Use the subtype equality decision from the induced adjacency lemma. -/
@[reducible]
def keptEq : DecidableEq ↥(kept f t r i h) :=
  fun a b => Subtype.instDecidableEq a b

attribute [local instance] keptEq

/-- A vertex of a retained class, with or without the extra interval witness. -/
def vertices (C : Retained) : C.val ≃ ((E) C).val where
  toFun x := ⟨⟨x.val, IntervalReach.contained f t r i h C.property.1 C.property.2 x.property⟩,
    x.property⟩
  invFun y := ⟨y.val.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inducing a graph on a set containing the entire block preserves
the internal radius. The projection law identifies both edge endpoints. -/
theorem induced_inside {X U : Type*} [Fintype X] [Fintype U] [DecidableEq X]
    (g : Graph X U) (s : Set X) [DecidablePred (· ∈ s)]
    (c : Set X) (d : Set s) (e : c ≃ d) (proj : ∀ x, (e x).val.val = x.val) :
    inside g c = inside (g.induced s) d := by
  apply inside_congr g (g.induced s) c d e
  intro x y
  rw [InternalWalks.adj_apply, proj, proj]

/-- No hypothesis on the ambient or interval radius is needed here. -/
theorem inside_eq (C : Retained) :
    inside G C.val = inside I ((E) C).val :=
  induced_inside G S C.val ((E) C).val (vertices f t r i h C) (fun _ => rfl)

theorem critical_iff (same : rho G = rho I) (C : Retained) :
    Critical G C.val ↔ Critical I ((E) C).val := by
  have left := C.property.1
  have right := ((E) C).property
  simp only [Critical, left, right, true_and, same, inside_eq f t r i h C]

/-- Directed reach between retained components, with arbitrary intermediates. -/
theorem reaches_iff (C D : Retained) :
    (G).reaches C.val D.val ↔ (I).reaches ((E) C).val ((E) D).val := by
  constructor
  · rintro ⟨x, hx, y, hy, p⟩
    let a := vertices f t r i h C ⟨x, hx⟩
    let b := vertices f t r i h D ⟨y, hy⟩
    exact ⟨a.val, a.property, b.val, b.property,
      (IntervalReach.reach_iff f t r i h a.val b.val).mpr p⟩
  · rintro ⟨x, hx, y, hy, p⟩
    exact ⟨x.val, hx, y.val, hy, (IntervalReach.reach_iff f t r i h x y).mp p⟩

/-- Restrict the component equivalence to critical classes. -/
def classes (same : rho G = rho I) :
    Selected ≃ {D : Set S // Critical I D} where
  toFun C :=
    let a : Retained := ⟨C.val, C.property.1.1, C.property.2⟩
    ⟨((E) a).val, (critical_iff f t r i h same a).mp C.property.1⟩
  invFun D :=
    let b : {D : Set S // (I).isSCC D} := ⟨D.val, D.property.1⟩
    let a := (E).symm b
    ⟨a.val, (critical_iff f t r i h same a).mpr (by
      change Critical I ((E) ((E).symm b)).val
      rw [Equiv.apply_symm_apply]
      exact D.property), a.property.2⟩
  left_inv C := by
    let a : Retained := ⟨C.val, C.property.1.1, C.property.2⟩
    have eq := congrArg Subtype.val ((E).symm_apply_apply a)
    exact Subtype.ext eq
  right_inv D := by
    let b : {D : Set S // (I).isSCC D} := ⟨D.val, D.property.1⟩
    have eq := congrArg Subtype.val ((E).apply_symm_apply b)
    exact Subtype.ext eq

theorem classes_reaches (same : rho G = rho I) (C D : Selected) :
    (G).reaches C.val D.val ↔
      (I).reaches (classes f t r i h same C).val (classes f t r i h same D).val :=
  reaches_iff f t r i h ⟨C.val, C.property.1.1, C.property.2⟩
    ⟨D.val, D.property.1.1, D.property.2⟩

end P2A.IntervalCritical
