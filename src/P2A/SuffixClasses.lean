import P2A.IntervalCritical
import P2A.IntervalRadius
import P2A.CriticalTypes
import P2A.ConvexClient

/-!
# Critical classes under suffix projection

The suffix starts at zero-based offset i and ends at depth t.
The class correspondence applies separately at each layer, even
before any possible stabilization of the counts.
-/

namespace P2A.SuffixClasses

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift P2A.ComponentSum
open scoped Classical Matrix.Norms.Operator P2A.TopTransport
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ) (last : i + r.val = t.val)

local notation "V" => Pair (Stack f t)
local notation "S" => kept f t r i last.le
local notation "G" => Machine.pairGraph (machine f t)
local notation "I" => restricted f t r i last.le
local notation "L" => IntervalLift.lift f t r i last.le

/-- First difference in the original coordinates. -/
theorem first_eq (x : S) :
    (CyclicLayer.first f t x.val).val =
      i + (CyclicLayer.first f r (vertex f t r i last.le x)).val := by
  let a := CyclicLayer.first f t x.val
  let y := vertex f t r i last.le x
  let b := CyclicLayer.first f r y
  have lo : i ≤ a.val := ((ConvexClient.mem_interval f t r i last.le x.val).mp x.property).1
  have ha : a.val < t.val := a.isLt
  have hb : b.val < r.val := b.isLt
  have pre := (CyclicLayer.prefix_iff f t x.val a.val).mpr le_rfl
  have sub := (CyclicLayer.prefix_iff f r y b.val).mpr le_rfl
  change a.val = i + b.val
  apply le_antisymm
  · by_contra! late
    exact CyclicLayer.first_diff f r y (pre (IntervalLift.index t r i last.le b) late)
  · by_contra! early
    let k : Fin r.val := ⟨a.val - i, by omega⟩
    have eq : IntervalLift.index t r i last.le k = a := Fin.ext (Nat.add_sub_of_le lo)
    have diff : x.val.val.1 a ≠ x.val.val.2 a := CyclicLayer.first_diff f t x.val
    apply diff
    rw [← eq]
    exact sub k (show a.val - i < b.val by omega)

/-- The fixed lower endpoint makes the numerical layer invariant. -/
theorem layer_eq (x : S) :
    (CyclicLayer.layer f r ((L).vertex x)).val = (CyclicLayer.layer f t x.val).val := by
  change r.val - (CyclicLayer.first f r (vertex f t r i last.le x)).val =
    t.val - (CyclicLayer.first f t x.val).val
  rw [first_eq f t r i last x]
  omega

/-- Every pair at a retained layer belongs to the induced graph. -/
theorem kept_of_layer (j : Layer r) (x : V)
    (hx : (CyclicLayer.layer f t x).val = j.val) : x ∈ S := by
  apply (ConvexClient.mem_interval f t r i last.le x).mpr
  change t.val - (CyclicLayer.first f t x).val = j.val at hx
  have hle := j.le
  have hlt := (CyclicLayer.first f t x).isLt
  omega

/-- Whole critical components at a numerical layer of the stack graph. -/
def stackFamily (d : Depth) (j : ℕ) : Set (Set (Pair (Stack f d))) :=
  {C | Critical (machine f d).pairGraph C ∧
    AtLevel (fun x => (CyclicLayer.layer f d x).val) j C}

/-- Whole critical components in the restriction, measured at ambient depth. -/
def suffixFamily (j : ℕ) : Set (Set S) :=
  {C | Critical I C ∧ AtLevel (fun x : S => (CyclicLayer.layer f t x.val).val) j C}

/-- Restrict by taking preimages. The inverse forgets the membership witness. -/
noncomputable def identify (j : Layer r) :
    ↥(stackFamily f t j.val) ≃ ↥(suffixFamily f t r i last j.val) := by
  have hr : 0 < r.val := j.pos.trans_le j.le
  have same : rho G = rho I := IntervalRadius.ambient_eq f t r i last.le hr
  let e := IntervalCritical.classes f t r i last.le same
  have subset (C : stackFamily f t j.val) : C.val ⊆ S :=
    fun x hx => kept_of_layer f t r i last j x (C.property.2 x hx)
  have meet (C : stackFamily f t j.val) : ∃ x ∈ C.val, x ∈ S := by
    obtain ⟨x, eq⟩ := C.property.1.1
    have hx : x ∈ C.val := by
      rw [eq]
      exact ⟨⟨0, ⟨.nil _⟩⟩, ⟨0, ⟨.nil _⟩⟩⟩
    exact ⟨x, hx, subset C hx⟩
  refine ⟨fun C => ⟨Subtype.val ⁻¹' C.val, ?_⟩,
    fun D => ⟨Subtype.val '' D.val, ?_⟩, ?_, ?_⟩
  · exact ⟨(e ⟨C.val, C.property.1, meet C⟩).property,
      fun x hx => C.property.2 x.val hx⟩
  · refine ⟨(e.symm ⟨D.val, D.property.1⟩).property.1, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    exact D.property.2 y hy
  · intro C
    apply Subtype.ext
    change Subtype.val '' ((Subtype.val : S → V) ⁻¹' C.val) = C.val
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, subset C hx⟩, hx, rfl⟩
  · intro D
    apply Subtype.ext
    change (Subtype.val : S → V) ⁻¹' (Subtype.val '' D.val) = D.val
    ext y
    constructor
    · rintro ⟨z, hz, eq⟩
      exact (Subtype.ext eq : z = y) ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩

/-- The count comparison uses the same diagonal index at both depths. -/
theorem card_eq (hp : 0 < CriticalSequence.R f) (j : Layer r) :
    Fintype.card ↥(stackFamily f r j.val) =
      Fintype.card ↥(suffixFamily f t r i last j.val) := by
  have hr : 0 < r.val := j.pos.trans_le j.le
  have ht : 0 < t.val := by omega
  let k : Layer t := ⟨j.val, j.pos, j.le.trans (by omega)⟩
  have small := (ConvexClient.counts f hp r hr j).1
  have large := (ConvexClient.counts f hp t ht k).1
  rw [← Nat.card_eq_fintype_card] at small large
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have eq : Nat.card ↥(stackFamily f r j.val) = Nat.card ↥(stackFamily f t j.val) :=
    small.trans large.symm
  exact eq.trans (Nat.card_congr (identify f t r i last j))

/-- Every critical lift of a selected base class stays in the chosen layer.
Only the forward part of the image condition is needed for this inclusion. -/
theorem saturated (j : Layer r) (D : stackFamily f r j.val)
    (C : Set S) (hc : CriticalOver L C D.val) :
    C ∈ suffixFamily f t r i last j.val := by
  refine ⟨hc.1, ?_⟩
  intro x hx
  exact (layer_eq f t r i last x).symm.trans (D.property.2 _ (hc.2 x hx))

/-- Exact image bijection, directed from the short stack to its unique lifts.
The fibre law quantifies over all upper sets, without a layer premise. -/
theorem matching (hp : 0 < CriticalSequence.R f) (j : Layer r) :
    ∃ e : ↥(stackFamily f r j.val) ≃ ↥(suffixFamily f t r i last j.val),
      ∀ D : stackFamily f r j.val, (L).vertex '' (e D).val = D.val ∧
        ∀ C : Set S, CriticalOver L C D.val ↔ C = (e D).val := by
  have hr : 0 < r.val := j.pos.trans_le j.le
  have pos := (IntervalRadius.positive f t r i last.le hr hp).2.1
  exact CriticalTypes.matching L (suffixFamily f t r i last j.val)
    (stackFamily f r j.val) pos (fun _ hd => hd.1)
    (fun d hd => saturated f t r i last j ⟨d, hd⟩) (card_eq f t r i last hp j)

theorem unique_lift (hp : 0 < CriticalSequence.R f) (j : Layer r) (D : stackFamily f r j.val) :
    ∃! C : Set S, CriticalOver L C D.val := by
  obtain ⟨e, he⟩ := matching f t r i last hp j
  exact CriticalTypes.unique_lift L e (fun d => (he d).2) D

end P2A.SuffixClasses
