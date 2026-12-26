import P2A.LabelsClosure

/-! Spatial labels and forward images of the output of a single cyclic component. -/
namespace P2A.LabelsReview
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.LabelCounts
open P2A.BlockEntropyLimit Filter
open scoped Classical Topology
attribute [local instance] P2A.Walks.walkEnum

universe w
variable {A : Type w} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
  (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] [DecidableEq A]

local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "U" => (presented H ins)
local notation "Y" => (presented H outs)
local notation "rD" => (CriticalLift.rho H)
local notation "W[" j "]" => (WindowGraph.graph H (j * f.span))
local notation "L[" j "]" => (RecodedPresentation.label H outs f j)
local notation "Z[" j "]" => (f.lineAt ⟨j⟩ '' Y)

/-- Fix the component before choosing the number of forward updates.
The path bounds include every starting vertex and every named internal edge. -/
theorem joint (hD : Graph.cyclic Q D) :
    IrreducibleSofic.{w,w,w} U ∧ IrreducibleSofic.{w,w,w} Y ∧
    f.onLine '' U = Y ∧
    BoundedBy H ins (Fintype.card D) ∧ BoundedBy H outs (Fintype.card D) ∧
    1 ≤ rD ∧ entropy U = Real.log rD ∧ entropy Y = Real.log rD ∧
    Tendsto (RecodedEntropy.rate U) atTop (𝓝 (Real.log rD)) ∧
    Tendsto (RecodedEntropy.rate Y) atTop (𝓝 (Real.log rD)) ∧
    ∀ j : ℕ, Graph.cyclic W[j] Set.univ ∧
      presented W[j] L[j] = Z[j] ∧
      BoundedBy W[j] L[j] (Fintype.card D * Fintype.card A ^ (j * f.span)) ∧
      CriticalLift.rho W[j] = rD ∧ IrreducibleSofic.{w,w,w} Z[j] ∧
      entropy Z[j] = Real.log rD ∧ entropy Z[j] = entropy Y ∧
      Tendsto (RecodedEntropy.rate Z[j]) atTop (𝓝 (Real.log rD)) := by
  obtain ⟨iu, iy, image, bu, bo, lo, hu, hy⟩ := LabelsClosure.base f D hD
  refine ⟨iu, iy, image, bu, bo, lo, hu.1, hy.1, hu.2.1, hy.2.1, ?_⟩
  intro j
  obtain ⟨cy, eq, cap, rad, hz⟩ := LabelsClosure.windows f D hD j
  exact ⟨cy, eq, cap, rad, LabelsClosure.recoded_sofic f D hD j,
    hz.1, hz.1.trans hy.1.symm, hz.2.1⟩

/-- The subsystem may be arbitrary subject to the four stated conditions.
Its comparison radius always belongs to the original internal graph. -/
theorem strict_drop (hD : Graph.cyclic Q D) {T X : Set (Line A)}
    (which : T = U ∨ T = Y ∨ ∃ j : ℕ, T = Z[j])
    (hne : X.Nonempty) (hc : IsClosed X) (hi : ∀ d : ℤ, shift d '' X = X)
    (proper : X ⊂ T) :
    entropy X < entropy T ∧ entropy X < Real.log rD ∧
    Tendsto (RecodedEntropy.rate X) atTop (𝓝 (entropy X)) := by
  have minimal : LabelsClosure.EntropyMinimalAt T rD := by
    obtain ⟨_, _, _, _, _, _, hu, hy⟩ := LabelsClosure.base f D hD
    rcases which with e | e | ⟨j, e⟩
    · rw [e]
      exact hu
    · rw [e]
      exact hy
    · rw [e]
      exact (LabelsClosure.windows f D hD j).2.2.2.2
  obtain ⟨ltLog, ltAmbient, lim⟩ := minimal.2.2 X hne hc hi proper
  exact ⟨ltAmbient, ltLog, lim⟩

end P2A.LabelsReview
