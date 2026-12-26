import P2A.StableCounts
import P2A.CriticalTypes
import P2A.IntervalCritical
import P2A.IntervalRadius

/-!
# Types of stable critical layers

A block begins at the first differing row of the designated layer.
Its lower end is free to lie strictly inside the ambient stack.
-/

namespace P2A.StableTypes

open P2A.Core P2A.Cascade P2A.ComponentSum P2A.IntervalLift P2A.CriticalLift
open scoped Classical Matrix.Norms.Operator P2A.TopTransport
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t : Depth) (j : Layer t) (w : Depth) (h : w.val ≤ j.val)

local notation "o₀" => (Depth.val t - Layer.val j)
local notation "V" => Pair (Stack f t)
local notation "G" => Machine.pairGraph (machine f t)

include h in
/-- The retained interval fits, including the case in which it ends at t. -/
theorem fit : o₀ + w.val ≤ t.val := by
  have := j.le
  omega

local notation "S" => kept f t w o₀ (fit t j w h)
local notation "I" => restricted f t w o₀ (fit t j w h)
local notation "P" => IntervalLift.lift f t w o₀ (fit t j w h)

/-- Whole critical components of the actual stack in a numerical layer. -/
def family (d : Depth) (k : ℕ) : Set (Set (Pair (Stack f d))) :=
  {C | Critical (machine f d).pairGraph C ∧
    AtLevel (fun x => (CyclicLayer.layer f d x).val) k C}

/-- Only classes with first difference at the initial row of the block. -/
def selected : Set (Set S) :=
  {U | Critical I U ∧ ∀ x ∈ U, (CyclicLayer.first f t x.val).val = o₀}

theorem layer_iff (x : V) :
    (CyclicLayer.layer f t x).val = j.val ↔ (CyclicLayer.first f t x).val = o₀ := by
  change t.val - (CyclicLayer.first f t x).val = j.val ↔ _
  have := j.le
  have bound := (CyclicLayer.first f t x).isLt
  omega

theorem retained (hw : 0 < w.val) (C : family f t j.val) : C.val ⊆ S := by
  intro x hx
  apply (ConvexClient.mem_interval f t w o₀ (fit t j w h) x).mpr
  rw [(layer_iff f t j x).mp (C.property.2 x hx)]
  exact ⟨le_rfl, Nat.lt_add_of_pos_right hw⟩

/-- Restrict a whole ambient class by preimage and invert by forgetting membership. -/
noncomputable def identify (hw : 0 < w.val) :
    ↥(family f t j.val) ≃ ↥(selected f t j w h) := by
  have eq := IntervalRadius.ambient_eq f t w o₀ (fit t j w h) hw
  let e := IntervalCritical.classes f t w o₀ (fit t j w h) eq
  refine ⟨fun C => ⟨Subtype.val ⁻¹' C.val, ?_⟩,
    fun U => ⟨Subtype.val '' U.val, ?_⟩, ?_, ?_⟩
  · obtain ⟨v,hv⟩ := LiftReach.scc_nonempty C.property.1.1
    exact ⟨(e ⟨C.val, C.property.1, v, hv, retained f t j w h hw C hv⟩).property,
      fun x hx => (layer_iff f t j x.val).mp (C.property.2 x.val hx)⟩
  · refine ⟨(e.symm ⟨U.val,U.property.1⟩).property.1, ?_⟩
    rintro x ⟨y,hy,rfl⟩
    exact (layer_iff f t j y.val).mpr (U.property.2 y hy)
  · intro C
    apply Subtype.ext
    change Subtype.val '' ((Subtype.val : S → V) ⁻¹' C.val) = C.val
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,retained f t j w h hw C hx⟩,hx,rfl⟩
  · intro U
    apply Subtype.ext
    change (Subtype.val : S → V) ⁻¹' (Subtype.val '' U.val) = U.val
    ext y
    constructor
    · rintro ⟨z,hz,eqv⟩
      exact (Subtype.ext eqv : z = y) ▸ hz
    · intro hy
      exact ⟨y,hy,rfl⟩

/-- Compare with the top layer at width w, using equality at just two indices. -/
theorem card_eq (hw : 0 < w.val) (hp : 0 < CriticalSequence.R f)
    (same : CriticalSequence.c f j.val = CriticalSequence.c f w.val) :
    Fintype.card ↥(family f w w.val) = Fintype.card ↥(selected f t j w h) := by
  have top := (ConvexClient.counts f hp w hw ⟨w.val,hw,le_rfl⟩).1
  have amb := (ConvexClient.counts f hp t (j.pos.trans_le j.le) j).1
  rw [← Nat.card_eq_fintype_card] at top amb
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have e : Nat.card ↥(family f w w.val) = Nat.card ↥(family f t j.val) :=
    top.trans (same.symm.trans amb.symm)
  exact e.trans (Nat.card_congr (identify f t j w h hw))

/-- A top-layer critical class consists of pairs first differing at row zero. -/
theorem top_first (D : family f w w.val) (y : Pair (Stack f w)) (hy : y ∈ D.val) :
    (CyclicLayer.first f w y).val = 0 := by
  have eq := D.property.2 y hy
  change w.val - (CyclicLayer.first f w y).val = w.val at eq
  have := (CyclicLayer.first f w y).isLt
  omega

/-- A lift over a type already has its first difference at the block start. -/
theorem saturated (hw : 0 < w.val) (D : family f w w.val)
    (U : Set S) (lifted : CriticalOver P U D.val) :
    U ∈ selected f t j w h := by
  refine ⟨lifted.1, ?_⟩
  intro x hx
  let y := (P).vertex x
  have at0 : CyclicLayer.first f w y = ⟨0, hw⟩ :=
    Fin.ext (top_first f w D y (lifted.2 x hx))
  have diff := CyclicLayer.first_diff f w y
  rw [at0] at diff
  have ne := (IntervalLift.first_row f t w o₀ (fit t j w h) hw x).mp diff
  have lo := (CyclicLayer.prefix_iff f t x.val o₀).mp x.property.1
  refine le_antisymm ?_ lo
  by_contra! late
  exact ne ((CyclicLayer.prefix_iff f t x.val (CyclicLayer.first f t x.val).val).mpr
    le_rfl ⟨o₀, lt_trans late (CyclicLayer.first f t x.val).isLt⟩ late)

/-- A bijection from types to whole ambient classes. Its inverse is induced by
the block projection. The fibre clause ranges over every restricted set. -/
def Correspondence : Prop :=
  ∃ e : ↥(family f w w.val) ≃ ↥(family f t j.val),
    ∀ D : family f w w.val,
      (P).vertex '' ((Subtype.val : S → V) ⁻¹' (e D).val) = D.val ∧
      ∀ U : Set S, CriticalOver P U D.val ↔ U = (Subtype.val : S → V) ⁻¹' (e D).val

theorem match_types (hw : 0 < w.val) (hp : 0 < CriticalSequence.R f)
    (same : CriticalSequence.c f j.val = CriticalSequence.c f w.val) :
    Correspondence f t j w h := by
  have pos := (IntervalRadius.positive f t w o₀ (fit t j w h) hw hp).2.1
  obtain ⟨e, spec⟩ := CriticalTypes.matching P (selected f t j w h) (family f w w.val)
    pos (fun _ hd => hd.1) (fun d hd => saturated f t j w h hw ⟨d,hd⟩)
    (card_eq f t j w h hw hp same)
  let a := identify f t j w h hw
  refine ⟨e.trans a.symm, ?_⟩
  intro D
  have law := spec D
  rw [← a.apply_symm_apply (e D)] at law
  exact law

/-- Each prescribed type is the projected image of exactly one ambient class. -/
theorem unique_ambient (corr : Correspondence f t j w h) (D : family f w w.val) :
    ∃! C : family f t j.val, (P).vertex '' ((Subtype.val : S → V) ⁻¹' C.val) = D.val := by
  obtain ⟨e,spec⟩ := corr
  refine ⟨e D, (spec D).1, ?_⟩
  intro C image
  obtain ⟨d,rfl⟩ := e.surjective C
  exact congrArg e (Subtype.ext ((spec d).1.symm.trans image))

/-- A fixed constant tail gives the type correspondence at every compatible cut. -/
theorem of_tail (hw : 0 < w.val) (hp : 0 < CriticalSequence.R f)
    (tail : ∀ n : ℕ, w.val ≤ n → CriticalSequence.c f n = CriticalSequence.c f w.val) :
    Correspondence f t j w h :=
  match_types f t j w h hw hp (tail j.val h)

/-- One depth, independent of both the ambient stack and its designated layer.
The type set is fixed before either of those parameters is introduced. -/
theorem stable_types (hp : 0 < CriticalSequence.R f)
    (cap : ∃ b : ℕ, ∀ n, 1 ≤ n → CriticalSequence.c f n ≤ b) :
    ∃ d : Depth, 0 < d.val ∧ 1 ≤ CriticalSequence.c f d.val ∧
      (∀ n : ℕ, d.val ≤ n → CriticalSequence.c f n = CriticalSequence.c f d.val) ∧
      ∀ (u : Depth) (k : Layer u) (le : d.val ≤ k.val),
        Correspondence f u k d le ∧
        ∀ D : family f d d.val, ∃! C : family f u k.val,
          (IntervalLift.lift f u d (u.val - k.val) (fit u k d le)).vertex ''
            ((Subtype.val : kept f u d (u.val - k.val) (fit u k d le) → Pair (Stack f u))
              ⁻¹' C.val) = D.val := by
  obtain ⟨n, b, st⟩ := StableCounts.from_sequence f hp cap
  obtain ⟨hn, hb, flat, _⟩ := st.1
  have eq := flat n le_rfl
  have tail : ∀ m, n ≤ m → CriticalSequence.c f m = CriticalSequence.c f n :=
    fun m hm => (flat m hm).trans eq.symm
  refine ⟨⟨n⟩, hn, hb.trans eq.symm.le, tail, ?_⟩
  intro u k le
  have corr := of_tail f u k ⟨n⟩ le hn hp tail
  exact ⟨corr, unique_ambient f u k ⟨n⟩ le corr⟩

end P2A.StableTypes
