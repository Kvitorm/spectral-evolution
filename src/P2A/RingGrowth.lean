import P2A.RingTrace
import P2A.PeriodSupport
import P2A.FiberLoss
import P2A.RadiusTransfer

/-! Trace support and common loss radius on indexed rings at fixed positive depth. -/
namespace P2A.RingGrowth
open P2A.Core Filter
open scoped Matrix.Norms.Operator ENNReal
noncomputable section

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- The graph has the full declared boundary, including repeated positions on short rings. -/
theorem eventually_collision_pos_iff :
    ∀ᶠ n : ℕ in atTop, 0 < RingTrace.collisionSeq f t n ↔
      ∃ D, (Iterate.Q f t ht).cyclic D ∧ PeriodSupport.period (Iterate.Q f t ht) D ∣ n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    PeriodSupport.eventually_trace_pos_iff (Iterate.Q f t ht)] with n hn h
  rw [RingTrace.collisionSeq_trace f t ht n hn]
  exact h

/-- Missing outputs. Only index zero is outside the width domain. -/
def G (n : ℕ) : ℝ :=
  if hn : 0 < n then (Fib.deficit (f.onRing ⟨n, hn⟩) t : ℝ) else 0

/-- Total base-two logarithmic loss, with the same width convention. -/
def L (n : ℕ) : ℝ :=
  if hn : 0 < n then FiberLoss.L (f.onRing ⟨n, hn⟩) t.val else 0

/-- Real form of the finite complex spectral radius. -/
def rho : ℝ :=
  (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix (RingTrace.Q f t ht))).toReal

include ht in
theorem finite_bounds (n : ℕ) (hn : 0 < n) :
    (G f ⟨1⟩ n ≤ G f t n ∧ G f t n ≤ (t.val : ℝ) * G f ⟨1⟩ n) ∧
    (2 * G f t n ≤ (RingTrace.collisionSeq f t n : ℝ) ∧
      (RingTrace.collisionSeq f t n : ℝ) ≤ (f.capacity : ℝ) ^ t.val * G f t n) ∧
    (2 * G f t n ≤ L f t n ∧
      L f t n ≤ 2 * Real.logb 2 ((f.capacity : ℝ) ^ t.val) * G f t n) := by
  have hc : RingTrace.collisionSeq f t n = Fib.collisions (f.onRing ⟨n, hn⟩) t :=
    RingTrace.collisionSeq_width f t ⟨n, hn⟩
  rw [hc]
  simp only [G, L, dif_pos hn]
  exact FiberLoss.finite_bounds (f.onRing ⟨n, hn⟩) (t := t.val)
    (RingBoundary.hasCap f ⟨n, hn⟩) ht

/-- All widths enter the limsups. Vanishing at zero radius has no lower cutoff. -/
theorem loss_growth :
    limsup (fun n : ℕ => (RingTrace.collisionSeq f t n : ℝ) ^ (1 / (n : ℝ))) atTop = rho f t ht ∧
    limsup (fun n : ℕ => G f t n ^ (1 / (n : ℝ))) atTop = rho f t ht ∧
    limsup (fun n : ℕ => L f t n ^ (1 / (n : ℝ))) atTop = rho f t ht ∧
    (rho f t ht = 0 → ∀ n : ℕ, 0 < n →
      RingTrace.collisionSeq f t n = 0 ∧ G f t n = 0 ∧ L f t n = 0) := by
  have b := finite_bounds f t ht
  have hM : 1 < f.capacity := (RingBoundary.hasCap f ⟨1, by decide⟩).1
  have h := RadiusTransfer.transfer_cap (RingTrace.Q f t ht)
    (fun n => (RingTrace.collisionSeq f t n : ℝ)) (G f t) (L f t) f.capacity t.val hM ht
    (fun n hn => congrArg (fun k : ℕ => (k : ℝ)) (RingTrace.collisionSeq_trace f t ht n hn))
    (fun n hn => (b n hn).2.1.1) (fun n hn => (b n hn).2.1.2)
    (fun n hn => (b n hn).2.2.1) (fun n hn => (b n hn).2.2.2)
  refine ⟨h.1, h.2.1, h.2.2.1, fun hz n hn => ?_⟩
  obtain ⟨hc, hg, hl⟩ := h.2.2.2 hz n hn
  exact ⟨Nat.cast_eq_zero.mp hc, hg, hl⟩

/-- Compare the same deficit sequence with the trace of the depth-one matrix.
The constants M and t are independent of width. -/
theorem rho_eq_one : rho f t ht = rho f ⟨1⟩ (by decide) := by
  have hM : 1 < f.capacity := (RingBoundary.hasCap f ⟨1, by decide⟩).1
  have hM' : 0 < (f.capacity : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hM)
  have ht' : 0 < (t.val : ℝ) := Nat.cast_pos.mpr ht
  have b := finite_bounds f t ht
  have b₁ := finite_bounds f ⟨1⟩ (by decide)
  refine (loss_growth f t ht).2.1.symm.trans ?_
  refine (RadiusTransfer.compare_trace (RingTrace.Q f ⟨1⟩ (by decide))
    (G f t) f.capacity t.val hM' ht' ?_ ?_).1
  · intro n hn
    rw [← RingTrace.collisionSeq_trace f ⟨1⟩ (by decide) n hn]
    have u := (b₁ n hn).2.1.2
    change _ ≤ (f.capacity : ℝ) ^ (1 : ℕ) * G f ⟨1⟩ n at u
    rw [pow_one] at u
    exact u.trans (mul_le_mul_of_nonneg_left (b n hn).1.1 hM'.le)
  · intro n hn
    rw [← RingTrace.collisionSeq_trace f ⟨1⟩ (by decide) n hn]
    have g : 0 ≤ G f ⟨1⟩ n := by
      simp only [G, dif_pos hn]
      exact Nat.cast_nonneg _
    refine (b n hn).1.2.trans (mul_le_mul_of_nonneg_left ?_ ht'.le)
    exact (le_mul_of_one_le_left g (by norm_num : (1 : ℝ) ≤ 2)).trans (b₁ n hn).2.1.1

/-- Equality also holds before taking the real values of the radii. -/
theorem spectralRadius_eq_one :
    spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix (RingTrace.Q f t ht)) =
      spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix (RingTrace.Q f ⟨1⟩ (by decide))) :=
  (ENNReal.toReal_eq_toReal_iff' (RingTrace.radius_finite f t ht)
    (RingTrace.radius_finite f ⟨1⟩ (by decide))).mp (rho_eq_one f t ht)

/-- Bijectivity concerns the original map, even when the zero radius is known at depth t. -/
theorem bijective_of_zero (hz : rho f t ht = 0) (n : Width) :
    Function.Bijective (f.onRing n) := by
  apply (FiberLoss.deficit_zero_iff (f.onRing n) (t := t.val) ht).mp
  have hg := ((loss_growth f t ht).2.2.2 hz n.val n.pos).2.1
  simpa only [G, dif_pos n.pos, Nat.cast_eq_zero] using hg

end
end P2A.RingGrowth
