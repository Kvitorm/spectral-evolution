import P2A.MissingWord
import P2A.AvoidanceRate

/-! Distinct spatial block counts for proper subshifts of a cyclic presentation. -/
namespace P2A.ProperBlockBound
open P2A.Core P2A.Walks P2A.TwoSidedLabels P2A.SoficPresentation
open P2A.MissingWord Matrix
universe u v w
variable {V : Type u} {E : Type v} {A : Type w}
  [Fintype V] [Fintype E] [Fintype A] [DecidableEq V] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]
  (G : Graph V E) (l : E → A)
local notation "R" => RingHom.mapMatrix (Nat.castRingHom ℝ) G.adj

/-- The constants depend on the missing word but work for every length.
No presentation, resolving property or entropy limit is required of Y. -/
theorem bound (hG : G.cyclic Set.univ) {s : ℝ} {v : V → ℝ}
    (hs : 0 < s) (hv : ∀ x, 0 < v x) (he : R *ᵥ v = s • v)
    {Y : Set (Line A)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hi : ∀ d : ℤ, shift d '' Y = Y) (hp : Y ⊂ presented G l) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < s ∧
      ∀ n : ℕ, 0 < Nat.card (spatialBlocks Y n) ∧
        (Nat.card (spatialBlocks Y n) : ℝ) ≤ K * θ ^ n := by
  obtain ⟨m, u, hm, _, _, ha, all⟩ := missing G l hne hc hi hp
  obtain ⟨K, θ, hK, ht, lt, rate⟩ :=
    AvoidanceRate.avoiding_names G l hG (reverseWord u) hm ha hs hv he
  refine ⟨K, θ, hK, ht, lt, ?_⟩
  intro n
  obtain ⟨_, pos, le⟩ := all n
  -- Both filters exclude the same contiguous scan infix.
  exact ⟨pos, (Nat.cast_le.mpr le).trans (rate n)⟩

end P2A.ProperBlockBound

