import P2A.ProperBlockBound
import P2A.BlockEntropyLimit
import P2A.RecodedEntropy

/-! Strict entropy comparison for a proper subshift of a labeled presentation. -/
namespace P2A.ProperEntropy
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.MissingWord
open P2A.BlockEntropyLimit Filter Matrix
open scoped Topology
universe u v w
variable {A : Type w}

/-- Both languages retain exactly the same integer origins and increasing sites. -/
theorem language_eq (Y : Set (Line A)) (n : ℕ) :
    Collar.language n Y = spatialBlocks Y n := by
  ext b
  constructor
  · rintro ⟨x, hx, a, h⟩
    exact ⟨x, hx, a, h⟩
  · rintro ⟨x, hx, a, h⟩
    exact ⟨x, hx, a, h⟩

theorem count_eq (Y : Set (Line A)) (n : ℕ) :
    RecodedEntropy.count Y n = Nat.card (spatialBlocks Y n) := by
  rw [RecodedEntropy.count, language_eq]

/-- The subadditive block limit is the limit in the forward recoding interface. -/
theorem rate_limit [Fintype A] {Y : Set (Line A)} (hne : Y.Nonempty) :
    Tendsto (RecodedEntropy.rate Y) atTop (𝓝 (entropy Y)) := by
  apply (entropy_limit Y hne).congr'
  filter_upwards with n
  rw [RecodedEntropy.rate, count_eq]

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  [Fintype A] [DecidableEq V] [DecidableEq A]
  [TopologicalSpace A] [DiscreteTopology A]
  (G : Graph V E) (l : E → A)
local notation "R" => RingHom.mapMatrix (Nat.castRingHom ℝ) G.adj

/-- The subshift needs no finite presentation. The upper comparison with
log s uses only the given positive right eigenpair and the block bound. -/
theorem strict (hG : G.cyclic Set.univ) {s : ℝ} {v : V → ℝ}
    (hs : 0 < s) (hv : ∀ x, 0 < v x) (he : R *ᵥ v = s • v)
    {Y : Set (Line A)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hi : ∀ d : ℤ, shift d '' Y = Y) (hp : Y ⊂ presented G l) :
    entropy Y < Real.log s ∧
      Tendsto (RecodedEntropy.rate Y) atTop (𝓝 (entropy Y)) := by
  obtain ⟨K, θ, hK, ht, gap, b⟩ :=
    ProperBlockBound.bound G l hG hs hv he hne hc hi hp
  exact ⟨entropy_lt_log Y hne hK ht gap (fun n => (b n).2), rate_limit hne⟩

/-- Identifying the ambient limit is an explicit additional premise. -/
theorem comparison (hG : G.cyclic Set.univ) {s : ℝ} {v : V → ℝ}
    (hs : 0 < s) (hv : ∀ x, 0 < v x) (he : R *ᵥ v = s • v)
    {Y : Set (Line A)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hi : ∀ d : ℤ, shift d '' Y = Y) (hp : Y ⊂ presented G l)
    (ambient : Tendsto (RecodedEntropy.rate (presented G l)) atTop (𝓝 (Real.log s))) :
    entropy Y < entropy (presented G l) := by
  have hX : (presented G l).Nonempty := hne.mono hp.1
  have eq : entropy (presented G l) = Real.log s :=
    tendsto_nhds_unique (rate_limit hX) ambient
  rw [eq]
  exact (strict G l hG hs hv he hne hc hi hp).1

end P2A.ProperEntropy

