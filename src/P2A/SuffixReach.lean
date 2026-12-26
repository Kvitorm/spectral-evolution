import P2A.SuffixClasses

/-!
# Reachability on retained stack layers

The index of a layer is counted from the bottom. The first i rows
are a common prefix. Projection is from the retained part of the
ambient pair graph to the full short pair graph.
-/

namespace P2A.SuffixReach

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift P2A.SuffixClasses
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ) (last : i + r.val = t.val)
  (hp : 0 < CriticalSequence.R f)

local notation "V" => Pair (Stack f t)
local notation "S" => kept f t r i last.le
local notation "G" => Machine.pairGraph (machine f t)
local notation "B" => Machine.pairGraph (machine f r)
local notation "I" => restricted f t r i last.le
local notation "L" => IntervalLift.lift f t r i last.le

/-- Every member of a class at a retained layer has a suffix vertex. -/
theorem contained (j : Layer r) (C : stackFamily f t j.val) : C.val ⊆ S :=
  fun x hx => kept_of_layer f t r i last j x (C.property.2 x hx)

/-- Identify each ambient layer with the corresponding short layer.
The inverse of the unique-lift matching points in the desired direction. -/
noncomputable def project (j : Layer r) :
    ↥(stackFamily f t j.val) ≃ ↥(stackFamily f r j.val) :=
  (identify f t r i last j).trans (Classical.choose (matching f t r i last hp j)).symm

local notation "P" => project f t r i last hp

/-- The image is exact and the full critical fibre is a singleton.
Dropping the membership witness in the preimage recovers the ambient class. -/
theorem fibre (j : Layer r) (C : stackFamily f t j.val) :
    (L).vertex '' ((Subtype.val : S → V) ⁻¹' C.val) = ((P) j C).val ∧
    ∀ U : Set S, CriticalOver L U ((P) j C).val ↔
      U = (Subtype.val : S → V) ⁻¹' C.val := by
  let e := Classical.choose (matching f t r i last hp j)
  let D := identify f t r i last j C
  have h := Classical.choose_spec (matching f t r i last hp j) (e.symm D)
  have eq : e (e.symm D) = D := e.apply_symm_apply D
  change (L).vertex '' (e (e.symm D)).val = (e.symm D).val ∧
    ∀ U : Set S, CriticalOver L U (e.symm D).val ↔ U = (e (e.symm D)).val at h
  rw [eq] at h
  exact h

/-- Membership in the short class is witnessed by an actual ambient vertex. -/
theorem mem_project (j : Layer r) (C : stackFamily f t j.val) (y : Pair (Stack f r)) :
    y ∈ ((P) j C).val ↔ ∃ x : S, x.val ∈ C.val ∧ (L).vertex x = y := by
  rw [← (fibre f t r i last hp j C).1]
  rfl

/-- The induced graph computes the original reach relation on these sets. -/
theorem restrict_reach (j k : Layer r)
    (C : stackFamily f t j.val) (D : stackFamily f t k.val) :
    (G).reaches C.val D.val ↔
      (I).reaches ((Subtype.val : S → V) ⁻¹' C.val) ((Subtype.val : S → V) ⁻¹' D.val) := by
  have hr := j.pos.trans_le j.le
  have same := IntervalRadius.ambient_eq f t r i last.le hr
  obtain ⟨x, hx⟩ := LiftReach.scc_nonempty C.property.1.1
  obtain ⟨y, hy⟩ := LiftReach.scc_nonempty D.property.1.1
  exact IntervalCritical.classes_reaches f t r i last.le same
    ⟨C.val, C.property.1, x, hx, contained f t r i last j C hx⟩
    ⟨D.val, D.property.1, y, hy, contained f t r i last k D hy⟩

/-- No ordering, separation or inequality assumption on the layers or classes. -/
theorem reach (j k : Layer r)
    (C : stackFamily f t j.val) (D : stackFamily f t k.val) :
    (G).reaches C.val D.val ↔ (B).reaches ((P) j C).val ((P) k D).val := by
  have src := (fibre f t r i last hp j C).2
  have tgt := (fibre f t r i last hp k D).2
  rw [restrict_reach f t r i last j k C D,
    CriticalLift.every_source L ((P) j C).property.1 ((P) k D).property.1]
  constructor
  · intro h U hu
    rw [(src U).mp hu]
    exact ⟨_, (tgt _).mpr rfl, h⟩
  · intro h
    obtain ⟨W, hw, path⟩ := h _ ((src _).mpr rfl)
    rw [(tgt W).mp hw] at path
    exact path

/-- Joint suffix theorem. One family works simultaneously for all endpoints. -/
theorem suffix (hr : 0 < r.val) (pos : 0 < CriticalSequence.R f) :
    (0 < t.val) ∧
    ∃ e : ∀ j : Layer r, ↥(stackFamily f t j.val) ≃ ↥(stackFamily f r j.val),
      (∀ (j : Layer r) (C : stackFamily f t j.val),
        C.val ⊆ S ∧ (L).vertex '' ((Subtype.val : S → V) ⁻¹' C.val) = (e j C).val) ∧
      (∀ (j k : Layer r) (C : stackFamily f t j.val) (D : stackFamily f t k.val),
        (G).reaches C.val D.val ↔ (B).reaches (e j C).val (e k D).val) :=
  ⟨by omega, project f t r i last pos,
    fun j C => ⟨contained f t r i last j C, (fibre f t r i last pos j C).1⟩,
    reach f t r i last pos⟩


/-- The underlying component determines its tag, even in an early layer. -/
theorem forget_injective :
    Function.Injective (fun x : (Σ j : Layer r, ↥(stackFamily f t j.val)) => x.2.val) := by
  rintro ⟨⟨j, hj, lj⟩, C⟩ ⟨⟨k, hk, lk⟩, D⟩ eq
  change C.val = D.val at eq
  obtain ⟨v, hv⟩ := LiftReach.scc_nonempty C.property.1.1
  have hw : v ∈ D.val := eq ▸ hv
  have jk : j = k := (C.property.2 v hv).symm.trans (D.property.2 v hw)
  subst k
  have cd : C = D := Subtype.ext eq
  subst D
  rfl

/-- The index is copied literally in each direction. -/
noncomputable def tagged : (Σ j : Layer r, ↥(stackFamily f t j.val)) ≃ (Σ j : Layer r, ↥(stackFamily f r j.val)) where
  toFun x := ⟨x.1, (P) x.1 x.2⟩
  invFun y := ⟨y.1, ((P) y.1).symm y.2⟩
  left_inv := by
    rintro ⟨j, C⟩
    simp
  right_inv := by
    rintro ⟨j, D⟩
    simp

local notation "E" => tagged f t r i last hp

/-- An equivalence preserving a tag and a relation also transports lists. -/
theorem transport {X Y Z : Type*} (e : X ≃ Y) (a : X → Z) (b : Y → Z)
    (R : X → X → Prop) (T : Y → Y → Prop)
    (tags : ∀ x, b (e x) = a x) (rel : ∀ x y, R x y ↔ T (e x) (e y)) (xs : List X) :
    (xs.map e).length = xs.length ∧
    (xs.map e).map b = xs.map a ∧
    ((xs.map e).Nodup ↔ xs.Nodup) ∧
    ((xs.map e).Pairwise T ↔ xs.Pairwise R) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.map_map, show b ∘ e = a from funext tags]
  · induction xs with
    | nil => simp
    | cons x xs ih => simp [List.nodup_cons, List.mem_map, e.injective.eq_iff, ih]
  · rw [List.pairwise_map]
    exact ⟨fun h => h.imp (fun {x y} hxy => (rel x y).mpr hxy),
      fun h => h.imp (fun {x y} hxy => (rel x y).mp hxy)⟩

/-- Project an arbitrary list, including empty lists and repeated tags. -/
theorem forward (xs : List (Σ j : Layer r, ↥(stackFamily f t j.val))) :
    (xs.map (E)).length = xs.length ∧
    (xs.map (E)).map Sigma.fst = xs.map Sigma.fst ∧
    ((xs.map (E)).Nodup ↔ xs.Nodup) ∧
    ((xs.map (E)).Pairwise (fun x y : (Σ j : Layer r, ↥(stackFamily f r j.val)) => (B).reaches x.2.val y.2.val) ↔ xs.Pairwise (fun x y : (Σ j : Layer r, ↥(stackFamily f t j.val)) => (G).reaches x.2.val y.2.val)) :=
  transport (E) Sigma.fst Sigma.fst (fun x y : (Σ j : Layer r, ↥(stackFamily f t j.val)) => (G).reaches x.2.val y.2.val) (fun x y : (Σ j : Layer r, ↥(stackFamily f r j.val)) => (B).reaches x.2.val y.2.val) (fun _ => rfl)
    (fun x y => reach f t r i last hp x.1 y.1 x.2 y.2) xs

/-- Lift a list back by the very same family of equivalences. -/
theorem backward (ys : List (Σ j : Layer r, ↥(stackFamily f r j.val))) :
    (ys.map (E).symm).length = ys.length ∧
    (ys.map (E).symm).map Sigma.fst = ys.map Sigma.fst ∧
    ((ys.map (E).symm).Nodup ↔ ys.Nodup) ∧
    ((ys.map (E).symm).Pairwise (fun x y : (Σ j : Layer r, ↥(stackFamily f t j.val)) => (G).reaches x.2.val y.2.val) ↔ ys.Pairwise (fun x y : (Σ j : Layer r, ↥(stackFamily f r j.val)) => (B).reaches x.2.val y.2.val)) := by
  refine transport (E).symm Sigma.fst Sigma.fst (fun x y : (Σ j : Layer r, ↥(stackFamily f r j.val)) => (B).reaches x.2.val y.2.val) (fun x y : (Σ j : Layer r, ↥(stackFamily f t j.val)) => (G).reaches x.2.val y.2.val) (fun _ => rfl) ?_ ys
  intro x y
  have rel : ∀ a b : (Σ j : Layer r, ↥(stackFamily f t j.val)), (fun x y : (Σ j : Layer r, ↥(stackFamily f t j.val)) => (G).reaches x.2.val y.2.val) a b ↔ (fun x y : (Σ j : Layer r, ↥(stackFamily f r j.val)) => (B).reaches x.2.val y.2.val) ((E) a) ((E) b) :=
    fun a b => reach f t r i last hp a.1 b.1 a.2 b.2
  have path := (rel ((E).symm x) ((E).symm y)).symm
  rw [(E).apply_symm_apply x, (E).apply_symm_apply y] at path
  exact path

end P2A.SuffixReach
