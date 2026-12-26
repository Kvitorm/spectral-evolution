import P2A.ProjectedSource
import P2A.SourceAge
import P2A.LabelsReview

namespace P2A.ProjectedAge

open P2A.Core P2A.TwoSidedLabels P2A.CriticalLift P2A.ProjectedParry
open P2A.SourceAge P2A.SourceAvoidance P2A.BlockEntropyLimit
open MeasureTheory Filter
open scoped Classical ENat
attribute [local instance] P2A.Walks.walkEnum
universe u v w s

variable {A : Type w} [Fintype A] [DecidableEq A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Ω : Type s} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

section Projection
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (label : E → A) (p : Ω → BiPath G) (f : Rule A)
    {l r : V → ℝ} {B : ℕ} {Y : Set (Line A)} (j : ℕ)
local notation "Z" => (aged f Y j)
local notation "z" => (output G label p)

/-- Use one spatial projection throughout. Neither support, measurability
of the output nor a cylinder estimate is an input. -/
theorem threshold (nr : NoReturn f) (hy : Y ∈ CriticalImage.outputs f)
    (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (image : presented G label = Z)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G)) :
    (∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → n ≤ j → ∃! y : Line A, f.lineAt ⟨n⟩ y = z x) ∧
    ∀ (t : Depth) (ht : 0 < t.val),
      (Z ∈ CriticalUnion.family f t ht ↔ j + 1 ≤ t.val) ∧
      (t.val ≤ j →
        (∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧
          ∀ (m : ℤ) (K : ℝ), Cut z m μ Z K → Estimate f t ht z m μ Z K C θ) ∧
        (∀ᵐ x ∂μ, ∃! y : Line A, f.lineAt t y = z x)) ∧
      (j + 1 ≤ t.val →
        (∀ u ∈ Z, ∃ x y : Line A, x ≠ y ∧ f.lineAt t x = u ∧ f.lineAt t y = u) ∧
        (∀ k : ℕ, ∀ a ∈ Collar.language k Z, ¬ reset f t ht k a)) := by
  have inputs := ProjectedSource.cut_inputs G label p hg cap hl hr law
  rw [image] at inputs
  obtain ⟨support, _, K, _, bound⟩ := inputs
  have obs := ProjectedSource.coordinate G label p law
  have cuts : ∀ m : ℤ, ∃ c, Cut z m μ Z c := fun m => ⟨K, (bound m).1⟩
  exact ⟨SourceAge.simultaneous f z ((orbit_iff f).mp nr) hy j obs support cuts,
    fun t ht => SourceAge.threshold f t ht z nr hy j obs support cuts⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The positive constant precedes the cut quantifier. The late
conclusion holds on the whole shift, even at the first late depth. -/
theorem uniform (hy : Y ∈ CriticalImage.outputs f)
    (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (image : presented G label = Z)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G)) :
    entropy Z = Real.log (rho G) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ m : ℤ, Cut z m μ Z K ∧
      Tendsto (fun n : ℕ => info μ z m n / (n : ℝ)) atTop (nhds (entropy Z))) ∧
    ∀ (t : Depth) (ht : 0 < t.val), j + 1 ≤ t.val →
        (∀ u ∈ Z, ∃ x y : Line A, x ≠ y ∧ f.lineAt t x = u ∧ f.lineAt t y = u) ∧
        (∀ k : ℕ, ∀ a ∈ Collar.language k Z, ¬ reset f t ht k a) := by
  have inputs := ProjectedSource.cut_inputs G label p hg cap hl hr law
  rw [image] at inputs
  exact ⟨inputs.2.1, inputs.2.2, fun t ht h => SourceAge.late f t ht hy h⟩

end Projection

section Window
variable (f : Rule A) [bd : DecidableEq (f.Boundary ⟨1⟩)] (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] (j : ℕ)

local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "Y" => (presented H outs)
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "Z" => (aged f Y j)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- Even at age zero these are the named walks and their spatial
labels, with the cap counting the original component vertices. -/
theorem window (hd : Critical Q D) :
    Y ∈ CriticalImage.outputs f ∧ Graph.cyclic W Set.univ ∧
    presented W L = Z ∧
    LabelCounts.BoundedBy W L (Fintype.card D * Fintype.card A ^ (j * f.span)) ∧
    rho W = rho H := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, windows⟩ :=
    LabelsReview.joint f D (critical_cyclic hd)
  obtain ⟨cy, eq, cap, rad, _⟩ := windows j
  exact ⟨⟨D, hd, rfl⟩, cy, eq, cap, rad⟩

set_option Elab.async false in
set_option maxHeartbeats 800000 in
/-- The recoded process gives one K for both the information and
synchronization conclusions at every cut. No process is constructed. -/
theorem recoded (p : Ω → BiPath W) {l r : LabelCounts.Path H (j * f.span) → ℝ}
    (nr : NoReturn f) (hd : Critical Q D)
    (hl : ∀ a : LabelCounts.Path H (j * f.span), 0 < l a)
    (hr : ∀ a : LabelCounts.Path H (j * f.span), 0 < r a)
    (law : Process W p μ l r (rho W)) :
    (∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → n ≤ j → ∃! y : Line A, f.lineAt ⟨n⟩ y = (output W L p) x) ∧
    (∀ (t : Depth) (ht : 0 < t.val), Z ∈ CriticalUnion.family f t ht ↔ j + 1 ≤ t.val) ∧
    (∀ (t : Depth) (ht : 0 < t.val), j + 1 ≤ t.val →
        (∀ u ∈ Z, ∃ x y : Line A, x ≠ y ∧ f.lineAt t x = u ∧ f.lineAt t y = u) ∧
        (∀ k : ℕ, ∀ a ∈ Collar.language k Z, ¬ reset f t ht k a)) ∧
    ∃ K : ℝ, 0 < K ∧
      (∀ m : ℤ, Cut (output W L p) m μ Z K ∧
        Tendsto (fun n : ℕ => info μ (output W L p) m n / (n : ℝ)) atTop (nhds (entropy Z))) ∧
      ∀ (t : Depth) (ht : 0 < t.val), t.val ≤ j →
        ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧
          ∀ m : ℤ, Estimate f t ht (output W L p) m μ Z K C θ := by
  obtain ⟨hy, cy, eq, cap, _⟩ := window f D j hd
  -- SourceAge uses pointwise decidable equality on the finite boundary.
  have same : @CriticalImage.outputs A _ f bd =
      @CriticalImage.outputs A _ f (fun a b => Fintype.decidablePiFintype a b) :=
    congrArg (@CriticalImage.outputs A _ f) (Subsingleton.elim _ _)
  rw [same] at hy
  obtain ⟨unique, ages⟩ := P2A.ProjectedAge.threshold W L p f j nr hy cy cap eq hl hr law
  obtain ⟨_, ⟨K, pos, cuts⟩, late⟩ := P2A.ProjectedAge.uniform W L p f j hy cy cap eq hl hr law
  refine ⟨unique, fun t ht => (ages t ht).1, late, K, pos, cuts, ?_⟩
  intro t ht early
  obtain ⟨C, θ, hc, hθ, gap, est⟩ := ((ages t ht).2.1 early).1
  exact ⟨C, θ, hc, hθ, gap, fun m => est m K (cuts m).1⟩

end Window
end P2A.ProjectedAge
