import P2A.PeripheralDifference
import P2A.CriticalSequence

/-!
All-width collision comparisons for the literal pair matrices.
Nonzero roots retain their algebraic multiplicities. The trace identity is
used only at positive widths, and both subtractions take place after casting.
-/

namespace P2A.CollisionPeripheral
open P2A.Core Filter Asymptotics
open P2A.RingTrace (collisionSeq)
open P2A.CriticalSequence (R)
open P2A.StackDivisibility (depthMultiplicity)
open scoped Topology Classical

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The ordered collision count is the power sum of the depth factor.
The positive width hypothesis is essential when discarding zero roots. -/
theorem collision_power_sum (d : ℕ) (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    (collisionSeq f ⟨d⟩ n : ℂ) =
      (((LayerTrace.P f d).map (Int.castRingHom ℂ)).roots.map fun z => z ^ n).sum := by
  rw [LayerTrace.P_pos f d hd, (IntegerFactor.factor_spec _).2.2,
    RingTrace.collisionSeq_trace f ⟨d⟩ hd n hn]
  exact (IntegerFactor.trace_cast (RingTrace.Q f ⟨d⟩ hd) n).symm.trans
    (TraceAssembly.trace_pow_pos _ hn)

/-- One bound works for the roots of every positive depth factor. -/
theorem root_bound (d : ℕ) (hd : 0 < d) (z : ℂ)
    (hz : z ∈ ((LayerTrace.P f d).map (Int.castRingHom ℂ)).roots) :
    ‖z‖ ≤ R f := by
  rw [LayerTrace.P_pos f d hd, (IntegerFactor.factor_spec _).2.2] at hz
  let M := (Nat.castRingHom ℂ).mapMatrix (RingTrace.Q f ⟨d⟩ hd)
  have mem : z ∈ M.charpoly.roots := (Multiset.mem_filter.mp hz).1
  have common : TraceGrowth.radius M = R f := RingGrowth.rho_eq_one f ⟨d⟩ hd
  exact (TraceGrowth.root_bound M z mem).trans_eq common

/-- No sampling of widths and no restriction to phases present in both spectra. -/
theorem complex_iff (hR : 0 < R f) (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => ((collisionSeq f ⟨a⟩ n : ℂ) -
      (k : ℂ) * (collisionSeq f ⟨b⟩ n : ℂ)) / (R f : ℂ) ^ n) atTop (𝓝 0) ↔
    ∀ z : ℂ, ‖z‖ = R f → depthMultiplicity f a z = k * depthMultiplicity f b z := by
  have key := PeripheralDifference.radius_iff _ _ k (R f) hR
    (root_bound f a ha) (root_bound f b hb)
  simp only [Polynomial.count_roots] at key
  unfold depthMultiplicity
  refine Iff.trans (tendsto_congr' ?_) key
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [collision_power_sum f a ha n hn, collision_power_sum f b hb n hn]

/-- The signed real little-o condition uses the same comparison on the circle. -/
theorem real_iff (hR : 0 < R f) (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (fun n : ℕ => (collisionSeq f ⟨a⟩ n : ℝ) -
      (k : ℝ) * (collisionSeq f ⟨b⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) ↔
    ∀ z : ℂ, ‖z‖ = R f → depthMultiplicity f a z = k * depthMultiplicity f b z := by
  have cast_limit (g : ℕ → ℝ) : Tendsto g atTop (𝓝 0) ↔
      Tendsto (fun n => (g n : ℂ)) atTop (𝓝 0) := by
    constructor
    · intro hg
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hg
    · intro hg
      simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
        (Complex.continuous_re.tendsto (0 : ℂ)).comp hg
  rw [isLittleO_iff_tendsto (fun n hn => ((pow_pos hR n).ne' hn).elim), cast_limit]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  exact complex_iff f hR a b k ha hb

/-- Specialization to the two sampled depths in the PowerC hypothesis. -/
theorem sampled (hR : 0 < R f) (p k : ℕ) (hp : 1 ≤ p) (hk : 2 ≤ k)
    (small : (fun n : ℕ => (collisionSeq f ⟨p*k⟩ n : ℝ) -
      (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)) :
    ∀ z : ℂ, ‖z‖ = R f → depthMultiplicity f (p*k) z = k * depthMultiplicity f p z :=
  (real_iff f hR (p*k) p k (Nat.mul_pos hp (by omega)) hp).mp small

end P2A.CollisionPeripheral
