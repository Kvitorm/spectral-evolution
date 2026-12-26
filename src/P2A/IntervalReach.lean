import P2A.IntervalLift
import P2A.CyclicLayer

/-! Walks and components in a first-difference interval of the stack graph. -/
namespace P2A.IntervalReach
open P2A.Core P2A.Cascade P2A.IntervalLift

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t r : Depth)
  (i : ℕ) (h : i + r.val ≤ t.val)

local notation "V" => Pair (Stack f t)
local notation "S" => kept f t r i h
local notation "G" => Machine.pairGraph (machine f t)
local notation "I" => restricted f t r i h

/-- A kept pair agrees before the interval but not through its end. -/
theorem window (x : V) :
    x ∈ S ↔ CyclicLayer.Prefix f t i x.val.1 x.val.2 ∧
      ¬ CyclicLayer.Prefix f t (i + r.val) x.val.1 x.val.2 := by
  change Keep f t r i h x.val.1 x.val.2 ↔ _
  rw [keep_iff]
  constructor
  · rintro ⟨p, k, _, hk, ne⟩
    exact ⟨p, fun e => ne (e k hk)⟩
  · rintro ⟨p, ne⟩
    refine ⟨p, ?_⟩
    by_contra no
    apply ne
    intro k hk
    by_cases lt : k.val < i
    · exact p k lt
    · exact Classical.byContradiction fun d => no ⟨k, le_of_not_gt lt, hk, d⟩

variable [DecidableEq A]

/-- Every cut of a walk with kept endpoints is kept, including either endpoint. -/
theorem between {x y z : V} {a b : ℕ} (p : (G).Walk x y a) (q : (G).Walk y z b)
    (hx : x ∈ S) (hz : z ∈ S) : y ∈ S := by
  have lo := ((window f t r i h x).mp hx).1
  have hi := ((window f t r i h z).mp hz).2
  exact (window f t r i h y).mpr ⟨CyclicLayer.prefix_walk f t p lo,
    fun e => hi (CyclicLayer.prefix_walk f t q e)⟩

/-- Erase only the endpoint membership certificates from each named edge. -/
noncomputable def forget {x y : S} {n : ℕ} (p : (I).Walk x y n) : (G).Walk x.val y.val n := by
  induction p with
  | nil x => exact .nil x.val
  | cons e _ ih => exact .cons e.val ih

/-- Restriction preserves the given walk itself, not just its length. -/
theorem restrict_walk {x y : V} {n : ℕ} (p : (G).Walk x y n)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∃ q : (I).Walk ⟨x, hx⟩ ⟨y, hy⟩ n, forget f t r i h q = p := by
  induction p with
  | nil x => exact ⟨.nil _, rfl⟩
  | cons e tail ih =>
    have mid := between f t r i h (.cons e (.nil _)) tail hx hy
    obtain ⟨q, eq⟩ := ih mid hy
    refine ⟨.cons (⟨e, hx, mid⟩ : Name f t r i h) q, ?_⟩
    exact congrArg (fun w => Graph.Walk.cons e w) eq

theorem reach_iff (x y : S) : (I).reach x y ↔ (G).reach x.val y.val := by
  constructor
  · rintro ⟨n, ⟨p⟩⟩
    exact ⟨n, ⟨forget f t r i h p⟩⟩
  · rintro ⟨n, ⟨p⟩⟩
    obtain ⟨q, _⟩ := restrict_walk f t r i h p x.property y.property
    exact ⟨n, ⟨q⟩⟩

/-- A whole ambient component lies inside as soon as one vertex does. -/
theorem contained {C : Set V} (hc : (G).isSCC C) (meet : ∃ x ∈ C, x ∈ S) : C ⊆ S := by
  obtain ⟨x, hx, keep⟩ := meet
  rw [DelayCycles.component_at hc hx]
  rintro y ⟨⟨_, ⟨p⟩⟩, _, ⟨q⟩⟩
  exact between f t r i h p q keep keep

theorem component_preimage (x : S) :
    Subtype.val ⁻¹' ((G).component x.val) = (I).component x := by
  ext y
  exact ((reach_iff f t r i h x y).and (reach_iff f t r i h y x)).symm

theorem component_image (x : S) :
    Subtype.val '' ((I).component x) = (G).component x.val := by
  rw [← component_preimage f t r i h x]
  have self : x.val ∈ (G).component x.val :=
    ⟨⟨0, ⟨.nil _⟩⟩, ⟨0, ⟨.nil _⟩⟩⟩
  have sub := contained f t r i h (C := (G).component x.val)
    ⟨x.val, rfl⟩ ⟨x.val, self, x.property⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hy
    exact ⟨⟨y, sub hy⟩, hy, rfl⟩

/-- Restriction and extension on vertex sets, with no cyclicity requirement. -/
def components :
    {C : Set V // (G).isSCC C ∧ ∃ x ∈ C, x ∈ S} ≃
      {D : Set S // (I).isSCC D} where
  toFun C := ⟨Subtype.val ⁻¹' C.val, by
    obtain ⟨x, hx, k⟩ := C.property.2
    refine ⟨⟨x, k⟩, ?_⟩
    rw [DelayCycles.component_at C.property.1 hx]
    exact component_preimage f t r i h ⟨x, k⟩⟩
  invFun D := ⟨Subtype.val '' D.val, by
    obtain ⟨x, hx⟩ := D.property
    rw [hx, component_image f t r i h x]
    exact ⟨⟨x.val, rfl⟩, x.val, ⟨⟨0, ⟨.nil _⟩⟩, ⟨0, ⟨.nil _⟩⟩⟩, x.property⟩⟩
  left_inv C := by
    apply Subtype.ext
    change Subtype.val '' ((Subtype.val : S → V) ⁻¹' C.val) = C.val
    obtain ⟨x, hx, k⟩ := C.property.2
    rw [DelayCycles.component_at C.property.1 hx]
    exact (congrArg (Set.image Subtype.val) (component_preimage f t r i h ⟨x, k⟩)).trans
      (component_image f t r i h ⟨x, k⟩)
  right_inv D := by
    apply Subtype.ext
    change (Subtype.val : S → V) ⁻¹' (Subtype.val '' D.val) = D.val
    ext y
    constructor
    · rintro ⟨z, hz, eq⟩
      exact (Subtype.ext eq : z = y) ▸ hz
    · intro hy
      exact ⟨y, hy, rfl⟩

end P2A.IntervalReach
