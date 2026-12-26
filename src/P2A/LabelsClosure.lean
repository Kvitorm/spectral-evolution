import P2A.LabelsAssembly
import P2A.ComponentDrop
import P2A.RecodedDrop

/-! Two spatial readouts of one cyclic component and all fixed forward
images of its output. Every radius below refers to the same internal graph. -/
namespace P2A.LabelsClosure
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.LabelCounts
open P2A.BlockEntropyLimit Filter
open scoped Classical Topology
attribute [local instance] P2A.Walks.walkEnum

universe u v w
variable {A : Type w} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]

/-- Ambient entropy and strict loss for every proper nonempty subshift.
The rates count spatial words at all integer offsets. -/
def EntropyMinimalAt (T : Set (Line A)) (r : ℝ) : Prop :=
  entropy T = Real.log r ∧
  Tendsto (RecodedEntropy.rate T) atTop (𝓝 (Real.log r)) ∧
  ∀ X : Set (Line A), X.Nonempty → IsClosed X → (∀ d : ℤ, shift d '' X = X) →
    X ⊂ T → entropy X < Real.log r ∧ entropy X < entropy T ∧
      Tendsto (RecodedEntropy.rate X) atTop (𝓝 (entropy X))

variable (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
  (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "U" => (presented H ins)
local notation "Y" => (presented H outs)
local notation "ρ" => (CriticalLift.rho H)
local notation "W[" j "]" => (WindowGraph.graph H (j * f.span))
local notation "L[" j "]" => (RecodedPresentation.label H outs f j)

/-- Both labels read the same named internal edges, in reverse scan order. -/
theorem base (hD : Graph.cyclic Q D) :
    IrreducibleSofic.{w,w,w} U ∧ IrreducibleSofic.{w,w,w} Y ∧
    f.onLine '' U = Y ∧
    BoundedBy H ins (Fintype.card D) ∧ BoundedBy H outs (Fintype.card D) ∧
    1 ≤ ρ ∧ EntropyMinimalAt U ρ ∧ EntropyMinimalAt Y ρ := by
  obtain ⟨iu, iy, eq, bu, bout, lo, lu, ly⟩ := LabelsAssembly.base f D hD
  obtain ⟨eu, ey⟩ := ComponentDrop.ambient f D hD
  exact ⟨iu, iy, eq, bu, bout, lo,
    ⟨eu, lu, fun _ => ComponentDrop.input_drop f D hD⟩,
    ⟨ey, ly, fun _ => ComponentDrop.output_drop f D hD⟩⟩

/-- The bound is independent of word length for each fixed j, including zero.
The entropy assertion concerns the spatial image itself. -/
theorem windows (hD : Graph.cyclic Q D) (j : ℕ) :
    Graph.cyclic W[j] Set.univ ∧
    presented W[j] L[j] = f.lineAt ⟨j⟩ '' Y ∧
    BoundedBy W[j] L[j] (Fintype.card D * Fintype.card A ^ (j * f.span)) ∧
    CriticalLift.rho W[j] = ρ ∧
    EntropyMinimalAt (f.lineAt ⟨j⟩ '' Y) ρ := by
  obtain ⟨hw, eq, bound, lim, _⟩ := LabelsAssembly.recoded f D hD j
  exact ⟨hw, eq, bound, WindowRadius.one_step_radius f D hD j,
    RecodedDrop.ambient f D hD j, lim, fun _ => RecodedDrop.strict f D hD j⟩

omit [DecidableEq A] in
/-- Restricting to the entire vertex set changes neither the paths nor
their spatial labels. This lets the component theorem apply to a window graph. -/
theorem full_sofic {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (l : E → A) (hg : G.cyclic Set.univ) :
    IrreducibleSofic.{u,v,w} (presented G l) := by
  -- Infer the restricted presentation with the component theorem's own enumeration.
  have transfer (S : Set (Line A)) (hs : IrreducibleSofic.{u,v,w} S)
      (eq : S = presented G l) : IrreducibleSofic.{u,v,w} (presented G l) := eq ▸ hs
  refine transfer _ (SoficPresentation.component G hg (fun e => l e.val)) ?_
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨⟨fun i => (p.val i).val, fun i => congrArg Subtype.val (p.property i)⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨fun i => ⟨p.val i, Set.mem_univ _, Set.mem_univ _⟩,
      fun i => Subtype.ext (p.property i)⟩, rfl⟩

/-- The aligned presentation supplies all five irreducible sofic fields. -/
theorem recoded_sofic (hD : Graph.cyclic Q D) (j : ℕ) :
    IrreducibleSofic.{w,w,w} (f.lineAt ⟨j⟩ '' Y) := by
  obtain ⟨hw, eq, _⟩ := windows f D hD j
  rw [← eq]
  exact full_sofic W[j] L[j] hw

/-- Equality follows from a lower bound on the entropy of a subshift. -/
theorem EntropyMinimalAt.rigid {B : Type w} [TopologicalSpace B]
    {T X : Set (Line B)} {r : ℝ}
    (h : EntropyMinimalAt T r) (hne : X.Nonempty) (hc : IsClosed X)
    (hi : ∀ d : ℤ, shift d '' X = X) (hs : X ⊆ T) (he : entropy T ≤ entropy X) :
    X = T := by
  apply Set.Subset.antisymm hs
  by_contra hn
  exact (not_lt_of_ge he) (h.2.2 X hne hc hi ⟨hs, hn⟩).2.1

/-- The ambient set may be either base shift or any fixed forward image
of the output. No finite presentation of X is required. -/
theorem rigidity (hD : Graph.cyclic Q D) {T X : Set (Line A)}
    (which : T = U ∨ T = Y ∨ ∃ j : ℕ, T = f.lineAt ⟨j⟩ '' Y)
    (hne : X.Nonempty) (hc : IsClosed X) (hi : ∀ d : ℤ, shift d '' X = X)
    (hs : X ⊆ T) (he : entropy T ≤ entropy X) : X = T := by
  have spec : EntropyMinimalAt T ρ := by
    obtain ⟨_, _, _, _, _, _, hu, hy⟩ := base f D hD
    rcases which with e | e | ⟨j, e⟩
    · rw [e]
      exact hu
    · rw [e]
      exact hy
    · rw [e]
      exact (windows f D hD j).2.2.2.2
  exact spec.rigid hne hc hi hs he

end P2A.LabelsClosure
