import P2A.Scalar
import P2A.CriticalSequence

/-!
Sampled equalities for the actual nonzero factors of the literal pair graph.
The discrepancies live in ℝ. The multiplicities and counts themselves live in ℕ.
-/

namespace P2A.SampledMultiplicity
open P2A.Core P2A.LayerMultiplicity
open P2A.StackDivisibility (depthMultiplicity)
open P2A.CriticalSequence (R c)
open P2A.ComponentSum (AtLevel)
open P2A.CriticalLift (Critical)
open scoped Classical

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- Convert the one-based partial sum to the multiplicity in the depth factor.
At depth zero both sides vanish. -/
theorem partialSum_eq (z : ℂ) (t : ℕ) :
    Scalar.partialSum (fun i => (m f i z : ℝ)) t = (depthMultiplicity f t z : ℝ) := by
  rw [depthMultiplicity_sum]
  unfold Scalar.partialSum
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), Finset.sum_range_succ,
      Nat.cast_add, ih]

variable {p k T : ℕ}

/-- The signed sampled discrepancy bounds the entire increase across layers. -/
theorem sample_bound (z : ℂ) (hz : z ≠ 0)
    (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    (m f T z : ℝ) - (m f 1 z : ℝ) ≤
      (depthMultiplicity f T z : ℝ) - (k : ℝ) * (depthMultiplicity f p z : ℝ) := by
  rw [← partialSum_eq, ← partialSum_eq]
  refine Scalar.powerLowerBound (fun i => (m f i z : ℝ)) hp hk hT ?_
  intro i hi j _ hij
  exact Nat.cast_le.mpr (m_mono f i j hi.1 hij z hz)

/-- Sum a constant prefix, with no condition on the point or the depth. -/
theorem flat_depth (z : ℂ) (r : ℕ)
    (flat : ∀ j : ℕ, 1 ≤ j → j ≤ r → m f j z = m f 1 z) :
    depthMultiplicity f r z = r * m f 1 z := by
  rw [depthMultiplicity_sum]
  calc
    _ = ∑ _i ∈ Finset.range r, m f 1 z := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact flat (i + 1) (Nat.succ_pos i) (Finset.mem_range.mp hi)
    _ = _ := by simp

/-- Sampling detects constancy at every layer, including the final one. -/
theorem sample_iff_layers (z : ℂ) (hz : z ≠ 0)
    (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    depthMultiplicity f T z = k * depthMultiplicity f p z ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ T → m f j z = m f 1 z := by
  have hpT : p ≤ T := hT ▸ Nat.le_mul_of_pos_right p (by omega : 0 < k)
  constructor
  · intro eq j hj hjT
    have h := sample_bound f z hz hp hk hT
    rw [eq, Nat.cast_mul, sub_self, sub_nonpos] at h
    have last : m f T z ≤ m f 1 z := Nat.cast_le.mp h
    exact le_antisymm ((m_mono f j T hj hjT z hz).trans last)
      (m_mono f 1 j le_rfl hj z hz)
  · intro flat
    have sum (r : ℕ) (hr : r ≤ T) : depthMultiplicity f r z = r * m f 1 z := by
      exact flat_depth f z r (fun j hj hjr => flat j hj (hjr.trans hr))
    rw [sum T le_rfl, sum p hpT, hT, Nat.mul_comm p k, Nat.mul_assoc]

/-- Equivalently the depth multiplicities agree with the depth-one slope. -/
theorem sample_iff_depths (z : ℂ) (hz : z ≠ 0)
    (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    depthMultiplicity f T z = k * depthMultiplicity f p z ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ T →
        depthMultiplicity f r z = r * depthMultiplicity f 1 z := by
  have hpT : p ≤ T := hT ▸ Nat.le_mul_of_pos_right p (by omega : 0 < k)
  constructor
  · intro eq r _ hr
    have flat := (sample_iff_layers f z hz hp hk hT).mp eq
    have first : depthMultiplicity f 1 z = m f 1 z := by
      rw [depthMultiplicity_sum]
      simp
    rw [first]
    exact flat_depth f z r (fun j hj hjr => flat j hj (hjr.trans hr))
  · intro linear
    rw [linear T (hp.trans hpT) le_rfl, linear p hp hpT, hT, Nat.mul_comm p k, Nat.mul_assoc]

/-- A simultaneous conclusion for all phases, whether or not they are roots. -/
theorem peripheral (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (sample : ∀ z : ℂ, ‖z‖ = R f →
      depthMultiplicity f T z = k * depthMultiplicity f p z) :
    ∀ z : ℂ, ‖z‖ = R f → ∀ r : ℕ, 1 ≤ r → r ≤ T →
      m f r z = m f 1 z ∧ depthMultiplicity f r z = r * depthMultiplicity f 1 z := by
  intro z hz r hr hrT
  have nz : z ≠ 0 := norm_pos_iff.mp (hR.trans_eq hz.symm)
  exact ⟨(sample_iff_layers f z nz hp hk hT).mp (sample z hz) r hr hrT,
    (sample_iff_depths f z nz hp hk hT).mp (sample z hz) r hr hrT⟩

/-- The positive real point of the circle computes the critical counts. -/
theorem critical_counts (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (sample : ∀ z : ℂ, ‖z‖ = R f →
      depthMultiplicity f T z = k * depthMultiplicity f p z) :
    ∀ j : ℕ, 1 ≤ j → j ≤ T → c f j = c f 1 := by
  intro j hj hjT
  have circle : ‖(R f : ℂ)‖ = R f := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  exact (peripheral f hR hp hk hT sample _ circle j hj hjT).1

/-- Only the layer index is bounded by T. The ambient depth can be larger. -/
theorem literal_count (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (sample : ∀ z : ℂ, ‖z‖ = R f →
      depthMultiplicity f T z = k * depthMultiplicity f p z)
    (t : Depth) (ht : 0 < t.val) (j : Layer t) (hj : j.val ≤ T) :
    Fintype.card {S : Set (Pair (f.Boundary t)) //
      Critical (Iterate.Q f t ht) S ∧
      AtLevel (fun q => (Merger.layer f t q).val) j.val S} = c f 1 :=
  (CriticalSequence.count f hR t ht j).trans
    (critical_counts f hR hp hk hT sample j.val j.pos hj)

end P2A.SampledMultiplicity
