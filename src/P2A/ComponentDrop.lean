import P2A.ComponentEntropy
import P2A.ComponentPerron
import P2A.ProperEntropy

/-! Entropy minimality of both spatial readouts of a cyclic one-step component. -/
namespace P2A.ComponentDrop
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.BlockEntropyLimit Filter
open scoped Topology
universe w
variable {A : Type w}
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


/-- The two ambient limits identify the same internal radius. -/
theorem ambient (hD : Graph.cyclic Q D) :
    entropy U = Real.log ρ ∧ entropy Y = Real.log ρ := by
  obtain ⟨_, _, li, ly, _⟩ := ComponentEntropy.entropy f D hD
  exact ⟨tendsto_nhds_unique (ProperEntropy.rate_limit (presented_nonempty Q hD ins)) li,
    tendsto_nhds_unique (ProperEntropy.rate_limit (presented_nonempty Q hD outs)) ly⟩

variable [TopologicalSpace A] [DiscreteTopology A] {X : Set (Line A)}

/-- Strict drop in the first inserted-input shift. -/
theorem input_drop (hD : Graph.cyclic Q D) (hne : X.Nonempty) (hc : IsClosed X)
    (hi : ∀ d : ℤ, shift d '' X = X) (hp : X ⊂ U) :
    entropy X < Real.log ρ ∧ entropy X < entropy U ∧
    Tendsto (RecodedEntropy.rate X) atTop (𝓝 (entropy X)) := by
  obtain ⟨hg, hr, v, hv, he⟩ := ComponentPerron.one_step_perron f D hD
  obtain ⟨lt, lim⟩ := ProperEntropy.strict H ins hg hr hv he hne hc hi hp
  exact ⟨lt, lt.trans_eq (ambient f D hD).1.symm, lim⟩

/-- Strict drop in the common output shift. -/
theorem output_drop (hD : Graph.cyclic Q D) (hne : X.Nonempty) (hc : IsClosed X)
    (hi : ∀ d : ℤ, shift d '' X = X) (hp : X ⊂ Y) :
    entropy X < Real.log ρ ∧ entropy X < entropy Y ∧
    Tendsto (RecodedEntropy.rate X) atTop (𝓝 (entropy X)) := by
  obtain ⟨hg, hr, v, hv, he⟩ := ComponentPerron.one_step_perron f D hD
  obtain ⟨lt, lim⟩ := ProperEntropy.strict H outs hg hr hv he hne hc hi hp
  exact ⟨lt, lt.trans_eq (ambient f D hD).2.symm, lim⟩

end P2A.ComponentDrop
