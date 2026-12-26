import P2A.SampledMultiplicity

/-!
A uniform exponential remainder from exact peripheral multiplicities.
The graph applications take the sampled equality as an explicit hypothesis.
-/

namespace P2A.PeripheralRemainder
open P2A.Core Filter Asymptotics
open P2A.CriticalSequence (R)
open P2A.StackDivisibility (depthMultiplicity)
open P2A.RingTrace (collisionSeq)
open scoped Classical

/-- The empty multiset admits a positive rate too. Repeated roots are counted. -/
theorem interior_bound (M : Multiset ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (inside : ∀ z ∈ M, ‖z‖ < ρ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ ∀ n : ℕ,
      ‖(M.map fun z => z ^ n).sum‖ ≤ (M.card : ℝ) * θ ^ n := by
  have gap : ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ ∀ z ∈ M, ‖z‖ ≤ θ := by
    induction M using Multiset.induction_on with
    | empty =>
      obtain ⟨θ, h, h'⟩ := exists_between hρ
      exact ⟨θ, h, h', by simp⟩
    | @cons a M ih =>
      obtain ⟨θ, h, h', hu⟩ := ih (fun z hz => inside z (Multiset.mem_cons.mpr (.inr hz)))
      have ha := inside a (Multiset.mem_cons_self a M)
      refine ⟨max θ ‖a‖, h.trans_le (le_max_left _ _), max_lt h' ha, ?_⟩
      intro z hz
      rcases Multiset.mem_cons.mp hz with rfl | hm
      · exact le_max_right _ _
      · exact (hu z hm).trans (le_max_left _ _)
  obtain ⟨θ, h, h', hu⟩ := gap
  refine ⟨θ, h, h', fun n => ?_⟩
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  let D := M.map (fun z => ‖z ^ n‖)
  have bound : ∀ x ∈ D, x ≤ θ ^ n := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg z) (hu z hz) n
  simpa only [D, Multiset.card_map, nsmul_eq_mul] using
    Multiset.sum_le_card_nsmul D (θ ^ n) bound

/-- Remove the circle exactly, before estimating either sum. -/
theorem cancel_boundary (A B : Multiset ℂ) (r : ℕ) (ρ : ℝ)
    (same : ∀ z : ℂ, ‖z‖ = ρ → A.count z = r * B.count z) (n : ℕ) :
    (A.map fun z => z ^ n).sum - (r : ℂ) * (B.map fun z => z ^ n).sum =
      ((A.filter fun z => ‖z‖ ≠ ρ).map fun z => z ^ n).sum -
        (r : ℂ) * ((B.filter fun z => ‖z‖ ≠ ρ).map fun z => z ^ n).sum := by
  let P : ℂ → Prop := fun z => ‖z‖ = ρ
  have mult (s : Multiset ℂ) (m : ℕ) (z : ℂ) :
      (m • s).count z = m * s.count z := by
    induction m with
    | zero => simp
    | succ m ih => rw [succ_nsmul, Multiset.count_add, ih, Nat.succ_mul]
  have eq : A.filter P = r • B.filter P := by
    apply Multiset.ext.mpr
    intro z
    rw [mult, Multiset.count_filter, Multiset.count_filter]
    by_cases hz : P z
    · simp only [if_pos hz, same z hz]
    · simp [hz]
  have scale (s : Multiset ℂ) (m : ℕ) :
      ((m • s).map fun z => z ^ n).sum = (m : ℂ) * (s.map fun z => z ^ n).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [succ_nsmul, Multiset.map_add, Multiset.sum_add, ih, Nat.cast_succ, add_mul, one_mul]
  have split (s : Multiset ℂ) : (s.map fun z => z ^ n).sum =
      ((s.filter P).map fun z => z ^ n).sum +
        ((s.filter fun z => ‖z‖ ≠ ρ).map fun z => z ^ n).sum := by
    rw [← Multiset.sum_add, ← Multiset.map_add]
    have e : s.filter P + s.filter (fun z => ‖z‖ ≠ ρ) = s := Multiset.filter_add_not P s
    rw [e]
  rw [split A, split B, eq, scale, mul_add, add_sub_add_left_eq_sub]

/-- Uniform constants over a finite prefix. The estimate and collision
interpretation below both use positive widths. -/
theorem uniform (A : ℕ → Multiset ℂ) (B : Multiset ℂ) (T : ℕ)
    (ρ : ℝ) (hρ : 0 < ρ) (ref : ∀ z ∈ B, ‖z‖ ≤ ρ)
    (disk : ∀ r, 1 ≤ r → r ≤ T → ∀ z ∈ A r, ‖z‖ ≤ ρ)
    (same : ∀ r, 1 ≤ r → r ≤ T → ∀ z : ℂ, ‖z‖ = ρ → (A r).count z = r * B.count z) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < ρ ∧ 0 ≤ K ∧ ∀ r, 1 ≤ r → r ≤ T → ∀ n : ℕ, 0 < n →
      ‖((A r).map fun z => z ^ n).sum - (r : ℂ) * (B.map fun z => z ^ n).sum‖ ≤
        K * θ ^ n := by
  let I (s : Multiset ℂ) := s.filter fun z => ‖z‖ ≠ ρ
  have strict (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ ρ) : ∀ z ∈ I s, ‖z‖ < ρ := by
    intro z hz
    obtain ⟨h, ne⟩ := Multiset.mem_filter.mp hz
    exact (hs z h).lt_of_ne ne
  obtain ⟨b, hb, hb', ub⟩ := interior_bound (I B) ρ hρ (strict B ref)
  induction T with
  | zero => exact ⟨b, 0, hb, hb', le_rfl, fun r hr ht => by omega⟩
  | succ t ih =>
    obtain ⟨c, L, hc, hc', hL, old⟩ := ih
      (fun r hr ht => disk r hr (Nat.le_succ_of_le ht))
      (fun r hr ht => same r hr (Nat.le_succ_of_le ht))
    let d := t + 1
    have hd : 1 ≤ d := Nat.succ_pos t
    obtain ⟨a, ha, ha', ua⟩ := interior_bound (I (A d)) ρ hρ
      (strict _ (disk d hd le_rfl))
    let θ := max c (max a b)
    let C : ℝ := ((I (A d)).card : ℝ) + (d : ℝ) * ((I B).card : ℝ)
    have hC : 0 ≤ C := by unfold C; positivity
    have hcθ : c ≤ θ := le_max_left _ _
    have haθ : a ≤ θ := (le_max_left a b).trans (le_max_right _ _)
    have hbθ : b ≤ θ := (le_max_right a b).trans (le_max_right _ _)
    refine ⟨θ, max L C, hc.trans_le hcθ, max_lt hc' (max_lt ha' hb'),
      hL.trans (le_max_left _ _), ?_⟩
    intro r hr ht n hn
    rcases Nat.eq_or_lt_of_le ht with eq | lt
    · subst r
      rw [cancel_boundary _ _ _ _ (same d hd le_rfl) n]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right L C)
        (pow_nonneg (hc.le.trans hcθ) n))
      unfold C
      rw [add_mul, mul_assoc]
      exact add_le_add
        ((ua n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le haθ n)
          (Nat.cast_nonneg _)))
        (mul_le_mul_of_nonneg_left ((ub n).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hb.le hbθ n) (Nat.cast_nonneg _))) (Nat.cast_nonneg _))
    · exact (old r hr (Nat.le_of_lt_succ lt) n hn).trans
        (mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hc.le hcθ n)
          (pow_nonneg hc.le n) (hL.trans (le_max_left _ _)))

universe u
variable {X : Type u} [Fintype X] [DecidableEq X] (f : Rule X)
variable {p k T : ℕ}

/-- A common rate and constant for the power sums of the mapped depth factors. -/
theorem depth_bound (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (sample : ∀ z : ℂ, ‖z‖ = R f →
      depthMultiplicity f T z = k * depthMultiplicity f p z) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧ ∀ r, 1 ≤ r → r ≤ T → ∀ n : ℕ, 0 < n →
      ‖(((LayerTrace.P f r).map (Int.castRingHom ℂ)).roots.map fun z => z ^ n).sum -
        (r : ℂ) * (((LayerTrace.P f 1).map (Int.castRingHom ℂ)).roots.map
          fun z => z ^ n).sum‖ ≤ K * θ ^ n := by
  let S (d : ℕ) := ((LayerTrace.P f d).map (Int.castRingHom ℂ)).roots
  have disk (d : ℕ) (hd : 1 ≤ d) : ∀ z ∈ S d, ‖z‖ ≤ R f := by
    intro z hz
    unfold S at hz
    rw [LayerTrace.P_pos f d hd, (IntegerFactor.factor_spec _).2.2] at hz
    let M := (Nat.castRingHom ℂ).mapMatrix (RingTrace.Q f ⟨d⟩ hd)
    have hm : z ∈ M.charpoly.roots := (Multiset.mem_filter.mp hz).1
    have he : TraceGrowth.radius M = R f :=
      congrArg ENNReal.toReal (RingGrowth.spectralRadius_eq_one f ⟨d⟩ hd)
    exact (TraceGrowth.root_bound M z hm).trans_eq he
  refine uniform S (S 1) T (R f) hR (disk 1 le_rfl) (fun r hr _ => disk r hr) ?_
  intro r hr ht z hz
  simp only [S, Polynomial.count_roots]
  exact (SampledMultiplicity.peripheral f hR hp hk hT sample z hz r hr ht).2

/-- The positive-width trace formula after removal of the zero roots. -/
theorem collision_moment (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (hn : 0 < n) :
    (collisionSeq f ⟨r⟩ n : ℂ) =
      (((LayerTrace.P f r).map (Int.castRingHom ℂ)).roots.map fun z => z ^ n).sum := by
  rw [RingTrace.collisionSeq_trace f ⟨r⟩ hr n hn, LayerTrace.P_pos f r hr,
    (IntegerFactor.factor_spec _).2.2]
  let Q := RingTrace.Q f ⟨r⟩ hr
  exact (IntegerFactor.trace_cast Q n).symm.trans (TraceAssembly.trace_pow_pos _ hn)

/-- Signed real differences on marked rings. The very same rate works both
pointwise for positive widths and asymptotically along all natural widths. -/
theorem collision_bound (hR : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (sample : ∀ z : ℂ, ‖z‖ = R f →
      depthMultiplicity f T z = k * depthMultiplicity f p z) :
    ∃ θ K : ℝ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧ ∀ r, 1 ≤ r → r ≤ T →
      (∀ n : ℕ, 0 < n →
        ‖(collisionSeq f ⟨r⟩ n : ℝ) - (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)‖ ≤ K * θ ^ n) ∧
      (fun n => (collisionSeq f ⟨r⟩ n : ℝ) - (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =O[atTop]
        (fun n : ℕ => θ ^ n) := by
  obtain ⟨θ, K, hθ, hθR, hK, bounds⟩ := depth_bound f hR hp hk hT sample
  refine ⟨θ, K, hθ, hθR, hK, fun r hr ht => ?_⟩
  have pos (n : ℕ) (hn : 0 < n) :
      ‖(collisionSeq f ⟨r⟩ n : ℝ) - (r : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)‖ ≤ K * θ ^ n := by
    rw [← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_natCast,
      collision_moment f r hr n hn, collision_moment f 1 le_rfl n hn]
    exact bounds r hr ht n hn
  refine ⟨pos, Asymptotics.IsBigO.of_bound K ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hθ n)] using pos n hn

end P2A.PeripheralRemainder
