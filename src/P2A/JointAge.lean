import P2A.JointAssembly
import P2A.OrbitAssembly
import P2A.SourceAge

namespace P2A.JointAge

open P2A.Core P2A.SourceAge P2A.SourceAvoidance P2A.BlockEntropyLimit
open MeasureTheory Filter
open scoped Classical ENat

universe u s
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
    {Y : Set (Line A)}

local notation "O" => (CriticalImage.outputs f)

/-- Apply the actual two ring limits at the single fixed horizon a+1
for each proposed return time a. The selected shift supplies positivity. -/
theorem orbit (joint : ∀ T : ℕ, 1 ≤ T → JointAssembly.Joint f T) (hy : Y ∈ O) :
    SourceAge.NoReturn f ∧ SourceAge.Separated f := by
  have hp := SourceAge.positive f hy
  have nr : SourceAge.NoReturn f := by
    intro X hx a ha
    have hT : 1 ≤ a + 1 := Nat.succ_pos a
    have eqs := JointAssembly.joint f hp hT
    have av := eqs.2.1.mp (eqs.1.mp (joint (a+1) hT))
    have bound := (OrbitAssembly.avoid_iff f (a+1) hp).1.mp av
    change OrbitCancellation.forward f a X ∉ O
    exact bound a ha (Nat.lt_succ_self a) X hx
  exact ⟨nr, (SourceAge.orbit_iff f).mp nr⟩

section Early
variable [TopologicalSpace A] [DiscreteTopology A]
    {Ω : Type s} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace A] [MeasurableSingletonClass A] (z : Ω → Line A)

/-- Constants may depend on the depth. A single full-measure event
works simultaneously for all positive depths through the age. -/
theorem early (joint : ∀ T : ℕ, 1 ≤ T → JointAssembly.Joint f T) (hy : Y ∈ O) (j : ℕ)
    (obs : ∀ i, Measurable fun x => z x i)
    (support : ∀ᵐ x ∂μ, z x ∈ aged f Y j)
    (cuts : ∀ m : ℤ, ∃ K, Cut z m μ (aged f Y j) K) :
    (∀ (t : Depth) (ht : 0 < t.val), t.val ≤ j →
      ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy (aged f Y j)) ∧
        ∀ (m : ℤ) (K : ℝ), Cut z m μ (aged f Y j) K →
          Estimate f t ht z m μ (aged f Y j) K C θ) ∧
    (∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → n ≤ j → ∃! y : Line A, f.lineAt ⟨n⟩ y = z x) := by
  obtain ⟨nr, sep⟩ := orbit f joint hy
  refine ⟨?_, SourceAge.simultaneous f z sep hy j obs support cuts⟩
  intro t ht hj
  have h := SourceAge.threshold f t ht z nr hy j obs support cuts
  exact (h.2.1 hj).1

end Early

/-- This branch needs only the critical seed and the depth inequality.
At the first late depth, including depth one for age zero, every point
is ambiguous and the wait is infinite at every cut. -/
theorem late_regime (hy : Y ∈ O) (j : ℕ) (t : Depth) (ht : 0 < t.val)
    (hj : j + 1 ≤ t.val) :
    (∀ u ∈ aged f Y j, ∃ x y : Line A, x ≠ y ∧ f.lineAt t x = u ∧ f.lineAt t y = u) ∧
    (∀ k : ℕ, ∀ w ∈ Collar.language k (aged f Y j), ¬ reset f t ht k w) ∧
    (∀ u ∈ aged f Y j, ∀ m : ℤ, SourceTail.wait id m (reset f t ht) u = ⊤) := by
  obtain ⟨multi, fail⟩ := SourceAge.late f t ht hy hj
  refine ⟨multi, fail, ?_⟩
  intro u hu m
  by_contra fin
  obtain ⟨k, _, hit⟩ := SourceAge.finite_wait f t ht id u m fin
  exact fail k _ ⟨u, hu, m, rfl⟩ hit

end P2A.JointAge
