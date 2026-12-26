import P2A.SpatialDetection
import P2A.TransitivePoint

/-! One-step images of irreducible sofic shifts at the critical entropy. -/
namespace P2A.CriticalImage
open P2A.Core P2A.SoficPresentation P2A.TailLanguage
open P2A.CriticalLift P2A.BlockEntropyLimit P2A.SpatialDetection
open scoped Classical
universe u v u' v' w

variable {A : Type w} [Fintype A] (f : Rule A)
  {X X' : Set (Line A)} {x : Line A}

/-- Equivariance uses the entire declared right context. -/
theorem commute (d : ℤ) (x : Line A) : shift d (f.onLine x) = f.onLine (shift d x) := by
  funext i
  have e : (fun j : Fin f.span => x (i + d + (j.val : ℤ) + 1)) =
      (fun j : Fin f.span => x (i + (j.val : ℤ) + 1 + d)) := by
    funext j
    exact congrArg x (by omega)
  simp only [shift, Rule.onLine, e]

variable [TopologicalSpace A] [DiscreteTopology A]

theorem continuous_rule : Continuous f.onLine := by
  apply continuous_pi
  intro i
  have ctx : Continuous (fun z : Line A => fun j : Fin f.span =>
      z (i + (j.val : ℤ) + 1)) := continuous_pi fun _ => continuous_apply _
  have loc : Continuous (fun p : (Fin f.span → A) × A => f.perm p.1 p.2) :=
    continuous_of_discreteTopology
  exact loc.comp (ctx.prodMk (continuous_apply i))

/-- In particular this applies to the nonempty closed invariant shift in Image. -/
theorem factor (hc : IsClosed X) (hi : ∀ d : ℤ, shift d '' X = X)
    (hx : RightTransitive X x) :
    RightTransitive (f.onLine '' X) (f.onLine x) ∧
    IsClosed (f.onLine '' X) ∧ ∀ d : ℤ, shift d '' (f.onLine '' X) = f.onLine '' X := by
  refine ⟨?_, (hc.isCompact.image (continuous_rule f)).isClosed, ?_⟩
  · simpa only [Rule.lineAt, Function.iterate_one] using image_transitive f 1 hx
  · intro d
    calc
      shift d '' (f.onLine '' X) = (fun y => shift d (f.onLine y)) '' X := Set.image_image _ _ _
      _ = (fun y => f.onLine (shift d y)) '' X := by simp only [commute]
      _ = f.onLine '' (shift d '' X) := (Set.image_image _ _ _).symm
      _ = f.onLine '' X := by rw [hi d]

/-- Density is in the subtype. Only the excluded set needs to be closed. -/
theorem outside (hX : IrreducibleSofic.{u,v,w} X) (hc : IsClosed X') (hn : ¬ X ⊆ X') :
    ∃ y, RightTransitive X y ∧ y ∉ X' := by
  have hd := TransitivePoint.dense_points hX.closed hX.invariant hX.irreducible
  by_contra! h
  have sub : {y : X | RightTransitive X y.val} ⊆ (Subtype.val : X → Line A) ⁻¹' X' :=
    fun y hy => h y.val hy
  apply hn
  intro y hy
  exact closure_minimal sub (hc.preimage continuous_subtype_val) (hd ⟨y, hy⟩)

/-- A failed inclusion orients the collision, without any transitivity claim
about the second antecedent. -/
theorem oriented (hX : IrreducibleSofic.{u,v,w} X) (hc : IsClosed X')
    (hn : ¬ X ⊆ X') (he : f.onLine '' X = f.onLine '' X') :
    ∃ y, RightTransitive X y ∧ y ∉ X' ∧
      ∃ z ∈ X', y ≠ z ∧ f.onLine y = f.onLine z := by
  obtain ⟨y, hy, ho⟩ := outside hX hc hn
  have hm : f.onLine y ∈ f.onLine '' X' := he ▸ Set.mem_image_of_mem f.onLine hy.1
  obtain ⟨z, hz, eq⟩ := hm
  exact ⟨y, hy, ho, z, hz, fun e => ho (e.symm ▸ hz), eq.symm⟩

theorem collision (hX : IrreducibleSofic.{u,v,w} X)
    (hX' : IrreducibleSofic.{u',v',w} X') (hn : X ≠ X')
    (he : f.onLine '' X = f.onLine '' X') :
    (∃ y, RightTransitive X y ∧ y ∉ X' ∧
      ∃ z ∈ X', y ≠ z ∧ f.onLine y = f.onLine z) ∨
    (∃ y, RightTransitive X' y ∧ y ∉ X ∧
      ∃ z ∈ X, y ≠ z ∧ f.onLine y = f.onLine z) := by
  by_cases h : X ⊆ X'
  · exact Or.inr (oriented f hX' hX.closed (fun h' => hn (Set.Subset.antisymm h h')) he.symm)
  · exact Or.inl (oriented f hX hX'.closed h he)

variable [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "U" => (inShift f ⟨1⟩ one_pos)
local notation "Y" => (outShift f ⟨1⟩ one_pos)

/-- Families are sets of whole shifts. Component witnesses need not be unique. -/
def inputs : Set (Set (Line A)) := {T | ∃ D, Critical Q D ∧ T = U D}

def outputs : Set (Set (Line A)) := {T | ∃ D, Critical Q D ∧ T = Y D}

/-- The same component presents the image. -/
theorem map_input (h : X ∈ inputs f) : f.onLine '' X ∈ outputs f := by
  obtain ⟨D, hd, rfl⟩ := h
  exact ⟨D, hd, (LabelsClosure.base f D (critical_cyclic hd)).2.2.1⟩

theorem from_partner (hp : 0 < rho Q) (hc : IsClosed X)
    (hi : ∀ d : ℤ, shift d '' X = X) (he : entropy X = Real.log (rho Q))
    (hx : RightTransitive X x) (hy : ∃ y, x ≠ y ∧ f.onLine x = f.onLine y) :
    X ∈ inputs f ∧ f.onLine '' X ∈ outputs f := by
  have ha : f.lineAt ⟨1⟩ x ∈ AmbiguityUnion.ambiguous f ⟨1⟩ := by
    apply (partner_iff f ⟨1⟩).mpr
    simpa only [Rule.lineAt, Function.iterate_one] using hy
  have det := input_iff f hx hc hi hp he.ge
  have hu : X ∈ inputs f := det.1.mpr (det.2.1.mpr ha)
  exact ⟨hu, map_input f hu⟩

/-- The transitive side and its image are detected even if only one
direction of failed inclusion is known. -/
theorem one_side (hp : 0 < rho Q) (hX : IrreducibleSofic.{u,v,w} X)
    (hX' : IrreducibleSofic.{u',v',w} X') (hx : entropy X = Real.log (rho Q))
    (hx' : entropy X' = Real.log (rho Q)) (hn : X ≠ X')
    (he : f.onLine '' X = f.onLine '' X') :
    (X ∈ inputs f ∧ f.onLine '' X ∈ outputs f) ∨
    (X' ∈ inputs f ∧ f.onLine '' X' ∈ outputs f) := by
  rcases collision f hX hX' hn he with
    ⟨a, ha, _, b, _, ne, eq⟩ | ⟨a, ha, _, b, _, ne, eq⟩
  · exact Or.inl (from_partner f hp hX.closed hX.invariant hx ha ⟨b, ne, eq⟩)
  · exact Or.inr (from_partner f hp hX'.closed hX'.invariant hx' ha ⟨b, ne, eq⟩)

omit [TopologicalSpace A] [DiscreteTopology A] [DecidableEq A] in
/-- Every particular antecedent of a critical output point has a partner.
There is no restriction on the partner's shift. -/
theorem has_partner {T : Set (Line A)} (hT : T ∈ outputs f) (hx : f.onLine x ∈ T) :
    ∃ y, x ≠ y ∧ f.onLine x = f.onLine y := by
  obtain ⟨D, _, rfl⟩ := hT
  have hm : f.lineAt ⟨1⟩ x ∈ AmbiguityUnion.ambiguous f ⟨1⟩ := by
    apply (converses f ⟨1⟩ one_pos D).1
    simpa only [Rule.lineAt, Function.iterate_one] using hx
  simpa only [Rule.lineAt, Function.iterate_one] using
    (partner_iff f ⟨1⟩ (x := x)).mp hm

/-- The return test is independent of any second shift. -/
theorem image_iff (hp : 0 < rho Q) (hX : IrreducibleSofic.{u,v,w} X)
    (hx : entropy X = Real.log (rho Q)) :
    f.onLine '' X ∈ outputs f ↔ X ∈ inputs f := by
  refine ⟨fun h => ?_, map_input f⟩
  obtain ⟨a, ha⟩ := (TransitivePoint.sofic hX).1
  have partner := has_partner f h (Set.mem_image_of_mem f.onLine ha.1)
  exact (from_partner f hp hX.closed hX.invariant hx ha partner).1

theorem both (hp : 0 < rho Q) (hX : IrreducibleSofic.{u,v,w} X)
    (hX' : IrreducibleSofic.{u',v',w} X') (hx : entropy X = Real.log (rho Q))
    (hx' : entropy X' = Real.log (rho Q)) (hn : X ≠ X')
    (he : f.onLine '' X = f.onLine '' X') :
    X ∈ inputs f ∧ X' ∈ inputs f := by
  rcases one_side f hp hX hX' hx hx' hn he with ⟨hu, hy⟩ | ⟨hu, hy⟩
  · exact ⟨hu, (image_iff f hp hX' hx').mp (he ▸ hy)⟩
  · exact ⟨(image_iff f hp hX hx).mp (he.symm ▸ hy), hu⟩

/-- Image, for the one-step ordered pair graph at positive radius. -/
theorem critical_image (hp : 0 < rho Q) (hX : IrreducibleSofic.{u,v,w} X)
    (hX' : IrreducibleSofic.{u',v',w} X') (hx : entropy X = Real.log (rho Q))
    (hx' : entropy X' = Real.log (rho Q)) :
    (X ≠ X' → f.onLine '' X = f.onLine '' X' → X ∈ inputs f ∧ X' ∈ inputs f) ∧
    (f.onLine '' X ∈ outputs f ↔ X ∈ inputs f) :=
  ⟨both f hp hX hX' hx hx', image_iff f hp hX hx⟩

end P2A.CriticalImage
