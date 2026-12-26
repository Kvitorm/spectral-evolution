import P2A.DepthRigidity
import P2A.CriticalImage

/- Critical output shifts as sets of lines. The outer family is a set of
sets, so different graph witnesses and coincident images count only once. -/
namespace P2A.CriticalUnion

open P2A.Core P2A.SoficPresentation P2A.TailLanguage P2A.SpatialDetection
open P2A.CriticalLift P2A.BlockEntropyLimit P2A.LabelsClosure
open scoped Classical
attribute [local instance] P2A.Walks.walkEnum

universe w
variable {A : Type w} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
local notation "M" => (AmbiguityUnion.ambiguous f)
local notation "F" => (f.lineAt)

/-- Point ambiguity. The point equality even allows zero depth. -/
theorem points :
    M t = ⋃ j < t.val, F ⟨j⟩ '' M ⟨1⟩ :=
  AmbiguityUnion.line_union f t

variable [DecidableEq A]
local notation "Q" => (Iterate.Q f t ht)
local notation "Q₁" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "Y₁" => (outShift f ⟨1⟩ one_pos)

/-- The actual positive-depth graph determines which shifts enter the family. -/
def family : Set (Set (Line A)) :=
  {Z | ∃ D, Critical Q D ∧ Z = outShift f t ht D}

/-- Elementwise images of the one-step output family, with the upper bound strict. -/
def orbit : Set (Set (Line A)) :=
  ⋃ j < t.val, (fun T : Set (Line A) => F ⟨j⟩ '' T) '' CriticalImage.outputs f

theorem first : family f ⟨1⟩ one_pos = CriticalImage.outputs f := rfl

variable {Z : Set (Line A)}

theorem family_ambiguous (hz : Z ∈ family f t ht) : Z ⊆ M t := by
  obtain ⟨D, _, rfl⟩ := hz
  exact (converses f t ht D).1

section Properties
variable [TopologicalSpace A] [DiscreteTopology A]

/-- Keep the radius of a possibly subcritical component for the converse. -/
theorem cyclic_image {D : Set (Pair (f.Boundary ⟨1⟩))} (hd : Graph.cyclic Q₁ D) (j : ℕ) :
    IrreducibleSofic.{w,w,w} (F ⟨j⟩ '' Y₁ D) ∧
    EntropyMinimalAt (F ⟨j⟩ '' Y₁ D) (inside Q₁ D) := by
  refine ⟨recoded_sofic f D hd j, ?_⟩
  rw [inside_induced]
  exact (windows f D hd j).2.2.2.2

theorem forward_properties (hz : Z ∈ CriticalImage.outputs f) (j : ℕ) :
    IrreducibleSofic.{w,w,w} (F ⟨j⟩ '' Z) ∧
    EntropyMinimalAt (F ⟨j⟩ '' Z) (rho Q₁) := by
  obtain ⟨D, hd, rfl⟩ := hz
  have r := cyclic_image f (critical_cyclic hd) j
  rw [hd.2.2] at r
  exact r

theorem depth_properties (hz : Z ∈ family f t ht) :
    IrreducibleSofic.{w,w,w} Z ∧ EntropyMinimalAt Z (rho Q₁) := by
  obtain ⟨D, hd, rfl⟩ := hz
  have cy := critical_cyclic hd
  refine ⟨(DepthRigidity.presentation f t ht D cy).2.1, ?_⟩
  have m := (DepthRigidity.minimal f t ht D cy).2.2
  rw [hd.2.2, DepthRigidity.common_radius f t ht] at m
  exact m

end Properties

theorem before_depth (hz : Z ∈ CriticalImage.outputs f) {j : ℕ} (hj : j < t.val) :
    F ⟨j⟩ '' Z ∈ family f t ht := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨hs, hm⟩ := forward_properties f hz j
  obtain ⟨z, htrans⟩ := (TransitivePoint.sofic hs).1
  have hp : 0 < rho Q₁ := by
    obtain ⟨_, hc, _⟩ := hz
    exact hc.2.1
  apply (DepthRigidity.output_criterion f t ht htrans hs.closed hs.invariant hp hm.1.ge).1.mpr
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [points]
  exact Set.mem_iUnion₂.mpr ⟨j, hj, y, family_ambiguous f ⟨1⟩ one_pos hz hy, rfl⟩

theorem forward : orbit f t ⊆ family f t ht := by
  intro T hT
  unfold orbit at hT
  obtain ⟨j, hj, Z, hz, rfl⟩ := Set.mem_iUnion₂.mp hT
  exact before_depth f t ht hz hj

/-- Finitely many cyclic witnesses suffice, even before testing criticality. -/
abbrev Index := Fin t.val × {D : Set (Pair (f.Boundary ⟨1⟩)) // Graph.cyclic Q₁ D}

def piece (i : Index f t) : Set (Line A) :=
  F ⟨i.1.val⟩ '' Y₁ i.2.val

section Cover
variable [TopologicalSpace A] [DiscreteTopology A]

theorem pieces :
    Finite (Index f t) ∧ ∀ i : Index f t, IrreducibleSofic.{w,w,w} (piece f t i) :=
  ⟨inferInstance, fun i => (cyclic_image f i.2.property i.1.val).1⟩

/-- Recur in the finite closed union. Only the right tail of the earlier
ambiguous point has to come from one cyclic component. -/
theorem closed_cover (hz : Z ∈ family f t ht) :
    IsClosed (⋃ i, piece f t i) ∧
    (∀ d : ℤ, shift d '' (⋃ i, piece f t i) = ⋃ i, piece f t i) ∧
    Z ⊆ ⋃ i, piece f t i := by
  obtain ⟨hf, hs⟩ := pieces f t
  have hc : IsClosed (⋃ i, piece f t i) := isClosed_iUnion_of_finite fun i => (hs i).closed
  have hi : ∀ d : ℤ, shift d '' (⋃ i, piece f t i) = ⋃ i, piece f t i := by
    intro d
    rw [Set.image_iUnion]
    have e : (fun i => shift d '' piece f t i) = piece f t := funext fun i => (hs i).invariant d
    exact congrArg (fun g : Index f t → Set (Line A) => ⋃ i, g i) e
  refine ⟨hc, hi, ?_⟩
  obtain ⟨z, hr⟩ := (TransitivePoint.sofic (depth_properties f t ht hz).1).1
  have ha := family_ambiguous f t ht hz hr.1
  rw [points] at ha
  obtain ⟨j, hj, y, hy, rfl⟩ := Set.mem_iUnion₂.mp ha
  obtain ⟨a, c, ne, ea, ec⟩ := hy
  obtain ⟨D, b, hd, tail, _⟩ := common_tail f ⟨1⟩ one_pos (ea.trans ec.symm) ne
  rw [ea] at tail
  let i : Index f t := (⟨j, hj⟩, ⟨D, hd⟩)
  have h : Tail (piece f t i) (F ⟨j⟩ y) b := image_tail f j tail
  apply subset_of_tail (b := b) hc hi hr.2
  intro s hs' n
  obtain ⟨x, hx, k, he⟩ := h s hs' n
  exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, k, he⟩

end Cover

/-- A point with the full language selects a single member of the cover. -/
theorem select_piece (hz : Z ∈ family f t ht) :
    ∃ i : Index f t, Z ⊆ piece f t i := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨z, hr⟩ := (TransitivePoint.sofic (depth_properties f t ht hz).1).1
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((closed_cover f t ht hz).2.2 hr.1)
  have hs := (pieces f t).2 i
  refine ⟨i, subset_of_tail (b := 0) hs.closed hs.invariant hr.2 ?_⟩
  exact fun a _ n => ⟨z, hi, a, rfl⟩

/-- A containing piece must already have the full radius. -/
theorem recover (hz : Z ∈ family f t ht) (i : Index f t) (sub : Z ⊆ piece f t i) :
    Critical Q₁ i.2.val ∧ Z = piece f t i := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨hs, hm⟩ := depth_properties f t ht hz
  have hp : 0 < rho Q₁ := by
    rw [← DepthRigidity.common_radius f t ht]
    obtain ⟨_, hc, _⟩ := hz
    exact hc.2.1
  obtain ⟨low, ub, _⟩ := component_size f i.2.property
  have pos := lt_of_lt_of_le zero_lt_one low
  have mi : EntropyMinimalAt (piece f t i) (inside Q₁ i.2.val) :=
    (cyclic_image f i.2.property i.1.val).2
  have cmp : entropy (piece f t i) ≤ entropy Z := by
    rw [mi.1, hm.1]
    exact Real.log_le_log pos ub
  have eq := mi.rigid hs.nonempty hs.closed hs.invariant sub cmp
  have rev : Real.log (rho Q₁) ≤ Real.log (inside Q₁ i.2.val) := by
    exact (hm.1.symm.trans ((congrArg entropy eq).trans mi.1)).le
  exact ⟨⟨i.2.property.1, hp, le_antisymm ub ((Real.log_le_log_iff hp pos).mp rev)⟩, eq⟩

theorem backward : family f t ht ⊆ orbit f t := by
  intro T hT
  obtain ⟨i, hi⟩ := select_piece f t ht hT
  obtain ⟨hd, eq⟩ := recover f t ht hT i hi
  unfold orbit
  exact Set.mem_iUnion₂.mpr ⟨i.1.val, i.1.isLt, Y₁ i.2.val, ⟨i.2.val, hd, rfl⟩, eq.symm⟩

/-- Point union and family union for each actual positive depth. No
positivity premise is needed since every critical witness carries it. -/
theorem both :
    (M t = ⋃ j < t.val, F ⟨j⟩ '' M ⟨1⟩) ∧
    family f t ht = ⋃ j < t.val, (fun T : Set (Line A) => F ⟨j⟩ '' T) '' CriticalImage.outputs f :=
  ⟨points f t, Set.Subset.antisymm (backward f t ht) (forward f t ht)⟩

theorem at_one :
    (⋃ j < (1 : ℕ), F ⟨j⟩ '' M ⟨1⟩) = M ⟨1⟩ ∧
    orbit f ⟨1⟩ = CriticalImage.outputs f :=
  ⟨(both f ⟨1⟩ one_pos).1.symm, (both f ⟨1⟩ one_pos).2.symm.trans (first f)⟩

end P2A.CriticalUnion
