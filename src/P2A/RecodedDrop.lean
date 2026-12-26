import P2A.LabelsAssembly
import P2A.WindowRadius
import P2A.ProperEntropy

/-! Strict entropy loss inside each fixed forward image of the output
shift of a cyclic one-step component. Windows retain named edges. -/
namespace P2A.RecodedDrop
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.BlockEntropyLimit Filter
open scoped Classical Topology
attribute [local instance] P2A.Walks.walkEnum
universe u v w

variable {A : Type w} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  [DecidableEq A] {X : Set (Line A)}

/-- A bound at the graph radius. The connecting power can depend on
both vertices. There is no assumption on the graph period or the label. -/
theorem cyclic_bound {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (l : E → A) (hg : G.cyclic Set.univ)
    (hne : X.Nonempty) (hc : IsClosed X) (hi : ∀ d : ℤ, shift d '' X = X)
    (hp : X ⊂ presented G l) :
    entropy X < Real.log (CriticalLift.rho G) ∧
    Tendsto (RecodedEntropy.rate X) atTop (𝓝 (entropy X)) := by
  obtain ⟨a, _⟩ := hg.2
  letI : Nonempty V := ⟨a⟩
  have reach (x y : V) : ∃ n : ℕ, 0 < n ∧ 0 < (G.adj ^ n) x y := by
    obtain ⟨n, hn, hxy⟩ := InternalWalks.cyclic_positive G hg
      ⟨x, Set.mem_univ _⟩ ⟨y, Set.mem_univ _⟩
    rw [InternalWalks.scc_pow G hg.1] at hxy
    exact ⟨n, hn, hxy⟩
  obtain ⟨_, hr, p, _, hpos, _, he, _⟩ := Positive.positive_eigenvectors G.adj reach
  exact ProperEntropy.strict G l hg hr hpos he hne hc hi hp

variable (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
  (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "Y" => (presented H outs)
local notation "ρ" => (CriticalLift.rho H)
local notation "W[" j "]" => (WindowGraph.graph H (j * f.span))
local notation "L[" j "]" => (RecodedPresentation.label H outs f j)

/-- The entropy of the actual spatial image, independently of any subset. -/
theorem ambient (hD : Graph.cyclic Q D) (j : ℕ) :
    entropy (f.lineAt ⟨j⟩ '' Y) = Real.log ρ := by
  have ne : (f.lineAt ⟨j⟩ '' Y).Nonempty :=
    (presented_nonempty Q hD outs).image _
  exact tendsto_nhds_unique (ProperEntropy.rate_limit ne)
    (LabelsAssembly.recoded f D hD j).2.2.2.1

/-- Every proper nonempty subshift of the image has smaller entropy,
including at depth zero. Neither limit nor an eigenpair is a premise. -/
theorem strict (hD : Graph.cyclic Q D) (j : ℕ)
    (hne : X.Nonempty) (hc : IsClosed X) (hi : ∀ d : ℤ, shift d '' X = X)
    (hp : X ⊂ f.lineAt ⟨j⟩ '' Y) :
    entropy X < Real.log ρ ∧ entropy X < entropy (f.lineAt ⟨j⟩ '' Y) ∧
    Tendsto (RecodedEntropy.rate X) atTop (𝓝 (entropy X)) := by
  obtain ⟨hw, eq, _⟩ := LabelsAssembly.recoded f D hD j
  have sub : X ⊂ presented W[j] L[j] := by rw [eq]; exact hp
  obtain ⟨gap, lim⟩ := cyclic_bound W[j] L[j] hw hne hc hi sub
  rw [WindowRadius.one_step_radius f D hD j] at gap
  exact ⟨gap, gap.trans_eq (ambient f D hD j).symm, lim⟩

end P2A.RecodedDrop
