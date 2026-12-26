import P2A.InternalWalks
import P2A.Positive
import P2A.Iterate

/-! Perron data for internal named walks. Matrix rows are sources.
The power witnessing connectivity can depend on both vertices. -/
namespace P2A.ComponentPerron
open P2A.Core P2A.InternalWalks Matrix
open scoped Matrix.Norms.Operator

universe u v w
local notation "R[" M "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) M
local notation "rad[" M "]" =>
  ENNReal.toReal (spectralRadius ℂ (RingHom.mapMatrix (Nat.castRingHom ℂ) M))

section Component
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {D : Set V} [DecidablePred (· ∈ D)]

/-- All vertices of a cyclic component still communicate internally, and
the positive diagonal witness rules out an isolated loopless singleton. -/
theorem internal_cyclic (hD : G.cyclic D) : (G.induced D).cyclic Set.univ := by
  obtain ⟨⟨a⟩, powers⟩ := cyclic_inputs G hD
  have conn (x y : D) : (G.induced D).reach x y := by
    obtain ⟨k,_,hk⟩ := powers x y
    exact ⟨k, (pow_pos_iff (G.induced D) x y k).mp hk⟩
  have sc : (G.induced D).isSCC Set.univ := by
    exact ⟨a, Set.ext fun b => ⟨fun _ => ⟨conn a b, conn b a⟩, fun _ => Set.mem_univ b⟩⟩
  obtain ⟨n,hn,hp⟩ := powers a a
  obtain ⟨p⟩ := (pow_pos_iff (G.induced D) a a n).mp hp
  exact cyclic_of_walk (G.induced D) sc (Set.mem_univ a) (Set.mem_univ a) hn p

/-- The internal adjacency has its own positive spectral radius. The same
positive column is available at every start for a weighted block estimate. -/
theorem component_perron (hD : G.cyclic D) :
    (G.induced D).cyclic Set.univ ∧
    0 < rad[(G.induced D).adj] ∧
    ∃ v : D → ℝ, (∀ x, 0 < v x) ∧
      R[(G.induced D).adj] *ᵥ v = rad[(G.induced D).adj] • v := by
  obtain ⟨ne, powers⟩ := cyclic_inputs G hD
  letI : Nonempty D := ne
  obtain ⟨_,hr,v,_,hv,_,he,_⟩ :=
    P2A.Positive.positive_eigenvectors (G.induced D).adj powers
  exact ⟨internal_cyclic G hD, hr, v, hv, he⟩
end Component

section OneStep
variable {A : Type w} [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
    (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)]
local notation "Q₁" => P2A.Iterate.Q f ⟨1⟩ one_pos
local notation "J" => (Graph.induced Q₁ D)

/-- Specialization to the one-step ordered-pair graph on the declared boundary. -/
theorem one_step_perron (hD : (Q₁).cyclic D) :
    (J).cyclic Set.univ ∧
    0 < rad[(J).adj] ∧
    ∃ v : D → ℝ, (∀ x, 0 < v x) ∧ R[(J).adj] *ᵥ v = rad[(J).adj] • v :=
  component_perron Q₁ hD
end OneStep
end P2A.ComponentPerron
