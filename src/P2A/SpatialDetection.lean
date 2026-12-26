import P2A.SpatialTailBlocks
import P2A.InternalAmbiguity
import P2A.TailLanguage

/-! Spatial detection on ordered pairs. Containment uses recurrence on a
right tail. The entropy and criticality implications are for one step. -/
namespace P2A.SpatialDetection
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation
open P2A.TailLanguage P2A.BlockEntropyLimit P2A.CriticalLift
open scoped Classical

universe u
variable {A : Type u} [Fintype A] (f : Rule A)
variable {Z W : Set (Line A)} {x y z : Line A}

section General
variable (t : Depth) (ht : 0 < t.val) [DecidableEq (f.Boundary t)]
local notation "Q" => (Iterate.Q f t ht)

/-- Output symbols of two-sided internal paths in spatial order. -/
def outShift (D : Set (Pair (f.Boundary t))) : Set (Line A) :=
  presented (Graph.induced Q D) (fun e => Machine.label (Iterate.scan f t ht) e.val)

/-- First inserted symbols on the same internal graph. -/
def inShift (D : Set (Pair (f.Boundary t))) : Set (Line A) :=
  presented (Graph.induced Q D) (fun e => InputLabels.input f t ht e.val)

/-- Only blocks starting at or beyond b are asserted admissible. -/
theorem common_tail (eq : f.lineAt t x = f.lineAt t y) (ne : x ≠ y) :
    ∃ D b, (Q).cyclic D ∧ Tail (outShift f t ht D) (f.lineAt t x) b ∧
      Tail (inShift f t ht D) x b := by
  obtain ⟨D, b, _, he, hw⟩ := SpatialTailBlocks.joint f t ht x y eq ne
  exact ⟨D, b, he.1, fun s hs n => (hw s hs n).2.1,
    fun s hs n => (hw s hs n).2.2.1⟩

variable [TopologicalSpace A] [DiscreteTopology A]

theorem detect_output (hz : RightTransitive Z z)
    (ha : z ∈ AmbiguityUnion.ambiguous f t) :
    ∃ D b, (Q).cyclic D ∧ Tail (outShift f t ht D) z b ∧ Z ⊆ outShift f t ht D := by
  obtain ⟨x, y, ne, hx, hy⟩ := ha
  obtain ⟨D, b, hd, ho, _⟩ := common_tail f t ht (hx.trans hy.symm) ne
  rw [hx] at ho
  have hs := (pair_labels f t ht D hd).1
  exact ⟨D, b, hd, ho, subset_of_tail hs.closed hs.invariant hz.2 ho⟩

omit [TopologicalSpace A] [DiscreteTopology A] [DecidableEq (f.Boundary t)] in
theorem partner_iff :
    f.lineAt t x ∈ AmbiguityUnion.ambiguous f t ↔
      ∃ y, x ≠ y ∧ f.lineAt t x = f.lineAt t y := by
  constructor
  · rintro ⟨a, b, hn, ha, hb⟩
    by_cases h : x = a
    · exact ⟨b, h.symm ▸ hn, hb.symm⟩
    · exact ⟨a, h, ha.symm⟩
  · rintro ⟨y, hn, he⟩
    exact ⟨x, y, hn, rfl, he.symm⟩

theorem detect_input (hx : RightTransitive Z x)
    (ha : f.lineAt t x ∈ AmbiguityUnion.ambiguous f t) :
    ∃ D b, (Q).cyclic D ∧ Tail (inShift f t ht D) x b ∧ Z ⊆ inShift f t ht D := by
  obtain ⟨_, hn, eq⟩ := (partner_iff f t).mp ha
  obtain ⟨D, b, hd, _, hi⟩ := common_tail f t ht eq hn
  have hs := (pair_labels f t ht D hd).2
  exact ⟨D, b, hd, hi, subset_of_tail hs.closed hs.invariant hx.2 hi⟩

/-- Simultaneous recurrence uses a single ordered collision and component. -/
theorem detect_both (hx : RightTransitive Z x) (hz : RightTransitive W (f.lineAt t x))
    (eq : f.lineAt t x = f.lineAt t y) (ne : x ≠ y) :
    ∃ D b, (Q).cyclic D ∧ Tail (outShift f t ht D) (f.lineAt t x) b ∧
      Tail (inShift f t ht D) x b ∧ W ⊆ outShift f t ht D ∧ Z ⊆ inShift f t ht D := by
  obtain ⟨D, b, hd, ho, hi⟩ := common_tail f t ht eq ne
  obtain ⟨so, si⟩ := pair_labels f t ht D hd
  exact ⟨D, b, hd, ho, hi, subset_of_tail so.closed so.invariant hz.2 ho,
    subset_of_tail si.closed si.invariant hx.2 hi⟩

end General

section One
variable [TopologicalSpace A] [DiscreteTopology A]
  [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "Y" => (outShift f ⟨1⟩ one_pos)
local notation "U" => (inShift f ⟨1⟩ one_pos)
variable {D : Set (Pair (f.Boundary ⟨1⟩))} {b : ℤ} {T : Set (Line A)}

/-- Either readout at a specified cutoff, with the comparison explicit. -/
theorem equal_of_tail (hd : (Q).cyclic D) (tag : T = U D ∨ T = Y D)
    (hx : RightTransitive Z x) (htail : Tail T x b) (hc : IsClosed Z)
    (hi : ∀ d : ℤ, shift d '' Z = Z) (he : entropy T ≤ entropy Z) : Z = T := by
  refine component_eq f D hd ?_ hx.2 htail ⟨x, hx.1⟩ hc hi he
  exact tag.elim Or.inl (fun h => Or.inr (Or.inl h))

/-- Identify the entropy in component_eq with the logarithm of the
principal block radius. Both presentations use the same block. -/
theorem component_size (hd : (Q).cyclic D) :
    1 ≤ inside Q D ∧ inside Q D ≤ rho Q ∧
    entropy (U D) = Real.log (inside Q D) ∧
    entropy (Y D) = Real.log (inside Q D) := by
  obtain ⟨_, _, _, _, _, low, hu, hy⟩ := LabelsClosure.base f D hd
  refine ⟨?_, inside_le hd.1, ?_, ?_⟩
  · rw [inside_induced]
    exact low
  · rw [inside_induced]
    exact hu.1
  · rw [inside_induced]
    exact hy.1

theorem entropy_comparison (hd : (Q).cyclic D)
    (hz : Real.log (rho Q) ≤ entropy Z) :
    entropy (U D) ≤ entropy Z ∧ entropy (Y D) ≤ entropy Z := by
  obtain ⟨low, le, hu, hy⟩ := component_size f hd
  have h := (Real.log_le_log (lt_of_lt_of_le zero_lt_one low) le).trans hz
  rw [hu, hy]
  exact ⟨h, h⟩

/-- At the ambient entropy threshold the detected component attains
the full radius. The ambient comparison is supplied by inside_le. -/
theorem critical_of_tail (hd : (Q).cyclic D) (tag : T = U D ∨ T = Y D)
    (hx : RightTransitive Z x) (htail : Tail T x b) (hc : IsClosed Z)
    (hi : ∀ d : ℤ, shift d '' Z = Z) (hp : 0 < rho Q)
    (hz : Real.log (rho Q) ≤ entropy Z) : Critical Q D ∧ Z = T := by
  obtain ⟨low, le, hu, hy⟩ := component_size f hd
  obtain ⟨eu, ey⟩ := entropy_comparison f hd hz
  have cmp : entropy T ≤ entropy Z := by
    rcases tag with h | h
    · rw [h]; exact eu
    · rw [h]; exact ey
  have eq := equal_of_tail f hd tag hx htail hc hi cmp
  have bound : Real.log (rho Q) ≤ Real.log (inside Q D) := by
    rw [eq] at hz
    rcases tag with h | h
    · rwa [h, hu] at hz
    · rwa [h, hy] at hz
  refine ⟨⟨hd.1, hp, le_antisymm le ?_⟩, eq⟩
  exact (Real.log_le_log_iff hp (lt_of_lt_of_le zero_lt_one low)).mp bound

theorem output_critical (hx : RightTransitive Z x)
    (ha : x ∈ AmbiguityUnion.ambiguous f ⟨1⟩)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q) (hz : Real.log (rho Q) ≤ entropy Z) :
    ∃ D, Critical Q D ∧ Z = Y D := by
  obtain ⟨D, _, hd, htail, _⟩ := detect_output f ⟨1⟩ one_pos hx ha
  exact ⟨D, critical_of_tail f hd (Or.inr rfl) hx htail hc hi hp hz⟩

theorem input_critical (hx : RightTransitive Z x)
    (ha : f.lineAt ⟨1⟩ x ∈ AmbiguityUnion.ambiguous f ⟨1⟩)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q) (hz : Real.log (rho Q) ≤ entropy Z) :
    ∃ D, Critical Q D ∧ Z = U D := by
  obtain ⟨D, _, hd, htail, _⟩ := detect_input f ⟨1⟩ one_pos hx ha
  exact ⟨D, critical_of_tail f hd (Or.inl rfl) hx htail hc hi hp hz⟩

end One

/-- Pointwise converses need only the internal presentations, at any
positive depth. In particular they apply to every critical component. -/
theorem converses (t : Depth) (ht : 0 < t.val) [DecidableEq (f.Boundary t)]
    (D : Set (Pair (f.Boundary t))) :
    outShift f t ht D ⊆ AmbiguityUnion.ambiguous f t ∧
    inShift f t ht D ⊆ f.lineAt t ⁻¹' AmbiguityUnion.ambiguous f t :=
  ⟨InternalAmbiguity.output_subset f t ht D, (InternalAmbiguity.input_subsets f t ht D).1⟩

section Equivalences
variable [TopologicalSpace A] [DiscreteTopology A]
  [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "Y" => (outShift f ⟨1⟩ one_pos)
local notation "U" => (inShift f ⟨1⟩ one_pos)
local notation "M" => (AmbiguityUnion.ambiguous f ⟨1⟩)
local notation "Iset" => (f.lineAt ⟨1⟩ ⁻¹' M)

/-- The supplied transitive point is essential for passing from
whole-set containment to a transitive witness without an existence theorem. -/
theorem output_iff (hx : RightTransitive Z x)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q) (hz : Real.log (rho Q) ≤ entropy Z) :
    ((∃ D, Critical Q D ∧ Z = Y D) ↔ Z ⊆ M) ∧
    (Z ⊆ M ↔ x ∈ M) ∧
    (x ∈ M ↔ ∃ z, RightTransitive Z z ∧ z ∈ M) := by
  have allPts : (∃ D, Critical Q D ∧ Z = Y D) → Z ⊆ M := by
    rintro ⟨D, _, h⟩
    rw [h]
    exact (converses f ⟨1⟩ one_pos D).1
  have onePt : ∀ {z}, RightTransitive Z z → z ∈ M → Z ⊆ M :=
    fun h ha => allPts (output_critical f h ha hc hi hp hz)
  refine ⟨⟨allPts, fun h => output_critical f hx (h hx.1) hc hi hp hz⟩,
    ⟨fun h => h hx.1, onePt hx⟩, ⟨fun h => ⟨x, hx, h⟩, ?_⟩⟩
  rintro ⟨z, ht, ha⟩
  exact onePt ht ha hx.1

theorem input_iff (hx : RightTransitive Z x)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q) (hz : Real.log (rho Q) ≤ entropy Z) :
    ((∃ D, Critical Q D ∧ Z = U D) ↔ Z ⊆ Iset) ∧
    (Z ⊆ Iset ↔ x ∈ Iset) ∧
    (x ∈ Iset ↔ ∃ z, RightTransitive Z z ∧ z ∈ Iset) := by
  have allPts : (∃ D, Critical Q D ∧ Z = U D) → Z ⊆ Iset := by
    rintro ⟨D, _, h⟩
    rw [h]
    exact (converses f ⟨1⟩ one_pos D).2
  have onePt : ∀ {z}, RightTransitive Z z → z ∈ Iset → Z ⊆ Iset :=
    fun h ha => allPts (input_critical f h ha hc hi hp hz)
  refine ⟨⟨allPts, fun h => input_critical f hx (h hx.1) hc hi hp hz⟩,
    ⟨fun h => h hx.1, onePt hx⟩, ⟨fun h => ⟨x, hx, h⟩, ?_⟩⟩
  rintro ⟨z, ht, ha⟩
  exact onePt ht ha hx.1

end Equivalences
end P2A.SpatialDetection
