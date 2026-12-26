import P2A.ComponentEntropy
import P2A.RecodedMultiplicity
import P2A.WindowCyclic

/-! The two spatial readouts and the output windows of one cyclic component.
All counts use named paths. The window bound is uniform in word length for fixed j. -/
namespace P2A.LabelsAssembly
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.LabelCounts Filter
open scoped Classical Topology
attribute [local instance] P2A.Walks.walkEnum

universe w
variable {A : Type w} [TopologicalSpace A] [DiscreteTopology A]
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
  (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "U" => (presented H ins)
local notation "Y" => (presented H outs)
local notation "ρ" => (ENNReal.toReal (spectralRadius ℂ
  (RingHom.mapMatrix (Nat.castRingHom ℂ) (Graph.adj H))))

local notation "W[" j "]" => (WindowGraph.graph H (j * f.span))
local notation "L[" j "]" => (RecodedPresentation.label H outs f j)

/-- Both shifts use the same internal edges and adjacency matrix. -/
theorem base (hD : Graph.cyclic Q D) :
    IrreducibleSofic.{w,w,w} U ∧ IrreducibleSofic.{w,w,w} Y ∧
    f.onLine '' U = Y ∧
    BoundedBy H ins (Fintype.card D) ∧ BoundedBy H outs (Fintype.card D) ∧
    1 ≤ ρ ∧
    Tendsto (RecodedEntropy.rate U) atTop (𝓝 (Real.log ρ)) ∧
    Tendsto (RecodedEntropy.rate Y) atTop (𝓝 (Real.log ρ)) := by
  obtain ⟨oy, iu⟩ := SoficPresentation.one_step_labels f D hD
  obtain ⟨lo, _, li, ly, _⟩ := ComponentEntropy.entropy f D hD
  exact ⟨iu, oy, TwoSidedLabels.one_step f D, InputLabels.internal_input_bound f ⟨1⟩ one_pos D,
    LabelCounts.internal_output_bound (Iterate.scan f ⟨1⟩ one_pos) D, lo, li, ly⟩

/-- The literal window presentation and the spatial image have the same
log rate as the original labels. Zero iterations are included. -/
theorem recoded (hD : Graph.cyclic Q D) (j : ℕ) :
    Graph.cyclic W[j] Set.univ ∧
    presented W[j] L[j] = f.lineAt ⟨j⟩ '' Y ∧
    BoundedBy W[j] L[j] (Fintype.card D * Fintype.card A ^ (j * f.span)) ∧
    Tendsto (RecodedEntropy.rate (f.lineAt ⟨j⟩ '' Y)) atTop (𝓝 (Real.log ρ)) ∧
    Tendsto (RecodedEntropy.rate (presented W[j] L[j])) atTop (𝓝 (Real.log ρ)) := by
  have eq := RecodedPresentation.presented_eq H outs f j
  have lim := (ComponentEntropy.entropy f D hD).2.2.2.2 j
  refine ⟨WindowCyclic.component_windows Q (j * f.span) hD, eq,
    RecodedMultiplicity.output f j D, lim, ?_⟩
  rw [eq]
  exact lim

end P2A.LabelsAssembly
