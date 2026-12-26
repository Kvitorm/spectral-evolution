import P2A.ProjectedParry
import P2A.SourceAvoidance

namespace P2A.ProjectedSource

open P2A.Core P2A.TwoSidedLabels P2A.CriticalLift P2A.ProjectedParry
open P2A.BlockEntropyLimit P2A.SourceAvoidance P2A.SpatialDetection
open MeasureTheory Filter
open scoped Classical ENat

universe u v w s
variable {V : Type u} {E : Type v} {A : Type w} {Ω : Type s}
    [Fintype V] [Fintype E] (G : Graph V E) (label : E → A)
    (p : Ω → BiPath G) [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {l r : V → ℝ} {B : ℕ}
    [DecidableEq V] [DecidableEq A] [Fintype A]
    [TopologicalSpace A] [DiscreteTopology A]

local notation "Z" => (presented G label)
local notation "z" => (output G label p)
local notation "H" => (entropy Z)

/-- The same spatial projection supplies support, positive-length
cylinder bounds and the rate, all with the presented entropy. -/
theorem cut_inputs (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G)) :
    (∀ᵐ x ∂μ, z x ∈ Z) ∧ H = Real.log (rho G) ∧
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℤ, Cut z m μ Z K ∧
      Tendsto (fun n : ℕ => info μ z m n / (n : ℝ)) atTop (nhds H) := by
  obtain ⟨hs, _, i, j, hK, cyl, rate⟩ := projected_law G label p hg cap hl hr law
  refine ⟨Eventually.of_forall hs, (identify G label hg cap).2.symm,
    (B : ℝ) * (l i * r j), hK, fun m => ⟨?_, rate m⟩⟩
  exact fun k hk a _ => cyl m k hk a

variable [MeasurableSpace A]

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem coordinate {L : ℝ} (law : Process G p μ l r L) (m : ℤ) :
    Measurable fun x => z x m := by
  have single (a : A) : MeasurableSet {x | z x m = a} := by
    have eq : {x | z x m = a} = {x | SourceTail.block z m 1 x = fun _ => a} := by
      ext x
      change z x m = a ↔ SourceTail.block z m 1 x = fun _ => a
      constructor
      · intro h
        funext i
        have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
        simpa only [SourceTail.block, hi, Nat.cast_zero, add_zero] using h
      · intro h
        simpa only [SourceTail.block, Fin.val_zero, Nat.cast_zero, add_zero] using congrFun h 0
    rw [eq]
    exact spatial_measurable G label p law m (n := 1) _
  intro T _
  have eq : (fun x => z x m) ⁻¹' T = ⋃ a ∈ T, {x | z x m = a} := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.biUnion (Set.toFinite T).countable (fun a _ => single a)

variable [MeasurableSingletonClass A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
local notation "Q" => (Iterate.Q f t ht)
local notation "Q₁" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "S" => (fun m => SourceTail.wait z m (reset f t ht))

/-- K, C and θ precede the cut quantifier. Estimate includes k = 0. -/
theorem common (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G))
    (hp : 0 < rho Q₁) (he : Real.log (rho Q₁) ≤ H)
    (outside : ¬ ∃ D, Critical Q D ∧ Z = outShift f t ht D) :
    ∃ K C θ : ℝ, 0 < K ∧ 0 < C ∧ 0 < θ ∧ θ < Real.exp H ∧
      ∀ m : ℤ, Cut z m μ Z K ∧ Estimate f t ht z m μ Z K C θ ∧
        Tendsto (fun n : ℕ => info μ z m n / (n : ℝ)) atTop (nhds H) := by
  obtain ⟨hs, _, K, hK, data⟩ := cut_inputs G label p hg cap hl hr law
  have irr := LabelsClosure.full_sofic G label hg
  obtain ⟨C, θ, hC, hθ, gap, est⟩ :=
    SourceAvoidance.source f t ht z irr hp he outside (coordinate G label p law) hs
  exact ⟨K, C, θ, hK, hC, hθ, gap, fun m =>
    ⟨(data m).1, est m K (data m).1, (data m).2⟩⟩

/-- Choose a single positive moment exponent inside the common gap. -/
theorem moment_rate (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G))
    (hp : 0 < rho Q₁) (he : Real.log (rho Q₁) ≤ H)
    (outside : ¬ ∃ D, Critical Q D ∧ Z = outShift f t ht D) :
    (∀ᵐ x ∂μ, ∀ m : ℤ, S m x ≠ ⊤) ∧
    ∃ a : ℝ, 0 < a ∧ ∀ m : ℤ,
      Summable (fun n : ℕ => Real.exp (a * ((n : ℝ) + 1)) *
        μ.real {x | S m x = ↑(n+1 : ℕ)}) ∧
      Tendsto (fun n : ℕ => info μ z m n / (n : ℝ)) atTop (nhds H) := by
  obtain ⟨_, _, θ, _, _, hθ, gap, data⟩ :=
    common G label p f t ht hg cap hl hr law hp he outside
  obtain ⟨a, ha, low⟩ := exists_between (sub_pos.mpr ((Real.log_lt_iff_lt_exp hθ).mpr gap))
  refine ⟨ae_all_iff.mpr (fun m => (data m).2.1.2.2.1), a, ha, fun m => ?_⟩
  have est := (data m).2.1
  exact ⟨est.2.2.2.2.2.2.1 a ha low, (data m).2.2⟩

end P2A.ProjectedSource
