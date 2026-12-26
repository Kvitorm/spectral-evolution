import P2A.TraceAssembly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.LiminfLimsup

open Filter Matrix
open scoped Topology ENNReal Matrix.Norms.Operator

/-! Exponential growth of power traces. The lower bound is frequent, so periodic
zeros and reducible matrices are allowed. -/

namespace P2A.TraceGrowth

/-- Repeated unit phases have positive multiplicities. Interior powers vanish. -/
theorem powers_not_tendsto_zero (D : Multiset ℂ)
    (bound : ∀ z ∈ D, ‖z‖ ≤ 1) (hit : ∃ z ∈ D, ‖z‖ = 1) :
    ¬ Tendsto (fun n : ℕ => (D.map fun z => z ^ n).sum) atTop (𝓝 0) := by
  classical
  intro h
  let S := D.toFinset
  let P := S.filter (fun z => ‖z‖ = 1)
  let I := S.filter (fun z => ¬ ‖z‖ = 1)
  let c := fun z => (D.count z : ℂ)
  have interior : Tendsto (fun n : ℕ => ∑ z ∈ I, c z * z ^ n) atTop (𝓝 0) := by
    have hi : ∀ z ∈ I, Tendsto (fun n : ℕ => c z * z ^ n) atTop (𝓝 0) := by
      intro z hz
      obtain ⟨hzS, hz1⟩ := Finset.mem_filter.mp hz
      have lt : ‖z‖ < 1 := lt_of_le_of_ne (bound z (Multiset.mem_toFinset.mp hzS)) hz1
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).const_mul (c z)
    simpa using tendsto_finset_sum I hi
  have peripheral : Tendsto (fun n : ℕ => ∑ z ∈ P, c z * z ^ n) atTop (𝓝 0) := by
    have hd := h.sub interior
    rw [sub_zero] at hd
    refine hd.congr' (Eventually.of_forall fun n => ?_)
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    exact sub_eq_of_eq_add (Finset.sum_filter_add_sum_filter_not S
      (fun z => ‖z‖ = 1) (fun z => c z * z ^ n)).symm
  obtain ⟨z, hz, hz1⟩ := hit
  have hzP : z ∈ P := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hz, hz1⟩
  have hc := MatrixProbe.separate P c (fun _ hP => (Finset.mem_filter.mp hP).2)
    peripheral z hzP
  exact (Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hz).ne') hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite real convention, including the zero-dimensional algebra. -/
noncomputable def radius (A : Matrix ι ι ℂ) : ℝ := (spectralRadius ℂ A).toReal

theorem radius_finite (A : Matrix ι ι ℂ) : spectralRadius ℂ A ≠ ∞ := by
  by_cases hs : (spectrum ℂ A).Nonempty
  · obtain ⟨z, _, hz⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hs
    rw [← hz]
    exact ENNReal.coe_ne_top
  · simp [spectralRadius, Set.not_nonempty_iff_eq_empty.mp hs]

theorem root_bound (A : Matrix ι ι ℂ) (z : ℂ) (hz : z ∈ A.charpoly.roots) :
    ‖z‖ ≤ radius A := by
  have hs : z ∈ spectrum ℂ A :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
  have h : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A := by
    unfold spectralRadius
    exact le_iSup₂ (α := ℝ≥0∞) z hs
  exact ENNReal.toReal_mono (radius_finite A) h

theorem root_at_radius (A : Matrix ι ι ℂ) (hr : 0 < radius A) :
    ∃ z ∈ A.charpoly.roots, ‖z‖ = radius A := by
  have hs : (spectrum ℂ A).Nonempty := by
    by_contra h
    simp [radius, spectralRadius, Set.not_nonempty_iff_eq_empty.mp h] at hr
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hs
  refine ⟨z, (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr
    (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz), ?_⟩
  rw [radius, ← he, ENNReal.coe_toReal]
  rfl

/-- A fixed multiple bounds all power traces, with multiplicities retained. -/
theorem trace_upper (A : Matrix ι ι ℂ) (n : ℕ) :
    ‖(A ^ n).trace‖ ≤ (A.charpoly.roots.card : ℝ) * radius A ^ n := by
  rw [TraceAssembly.trace_pow]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  let D := A.charpoly.roots.map (fun z => ‖z ^ n‖)
  have h : ∀ x ∈ D, x ≤ radius A ^ n := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (root_bound A z hz) n
  simpa only [D, Multiset.card_map, nsmul_eq_mul] using
    Multiset.sum_le_card_nsmul D (radius A ^ n) h

/-- Normalization maps the root multiset occurrence by occurrence. -/
theorem normalized_trace (A : Matrix ι ι ℂ) (n : ℕ) :
    let D := A.charpoly.roots.map (fun z => z / (radius A : ℂ))
    (D.map fun z => z ^ n).sum = (A ^ n).trace / (radius A : ℂ) ^ n := by
  dsimp only
  rw [Multiset.map_map, TraceAssembly.trace_pow]
  simp only [Function.comp_def, div_pow]
  simp only [div_eq_mul_inv, Multiset.sum_map_mul_right]

/-- An exponential lower bound on arbitrarily large indices. -/
theorem trace_frequent (A : Matrix ι ι ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c * radius A ^ n ≤ ‖(A ^ n).trace‖ := by
  have hr : 0 ≤ radius A := ENNReal.toReal_nonneg
  rcases hr.eq_or_lt with h | hp
  · refine ⟨1, one_pos, Eventually.frequently ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← h, zero_pow hn.ne', mul_zero]
    exact norm_nonneg _
  let D := A.charpoly.roots.map (fun z => z / (radius A : ℂ))
  have nr : ‖(radius A : ℂ)‖ = radius A := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have bound : ∀ z ∈ D, ‖z‖ ≤ 1 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_div, nr, div_le_one hp]
    exact root_bound A w hw
  have hit : ∃ z ∈ D, ‖z‖ = 1 := by
    obtain ⟨w, hw, he⟩ := root_at_radius A hp
    refine ⟨_, Multiset.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [norm_div, nr, he, div_self hp.ne']
  by_contra bad
  apply powers_not_tendsto_zero D bound hit
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have ev : ∀ᶠ n : ℕ in atTop, ¬ ε * radius A ^ n ≤ ‖(A ^ n).trace‖ :=
    not_not.mp (fun hf => bad ⟨ε, hε, hf⟩)
  filter_upwards [ev] with n hn
  rw [dist_zero_right, show (D.map fun z => z ^ n).sum =
    (A ^ n).trace / (radius A : ℂ) ^ n from normalized_trace A n,
    norm_div, norm_pow, nr, div_lt_iff₀ (pow_pos hp n)]
  exact lt_of_not_ge hn

/-- Taking kth roots absorbs a fixed positive factor, even for R = 0. -/
theorem root_scale {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (c * R ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 R) := by
  have h : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ)) * R) atTop (𝓝 R) := by
    simpa using ((tendsto_const_nhds (x := c)).rpow
      tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')).mul_const R
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Real.mul_rpow hc.le (pow_nonneg hR n), one_div, Real.pow_rpow_inv_natCast hR hn.ne']

/-- A real root limsup criterion. Lower bounds need only occur frequently. -/
theorem limsup_of_bounds {t : ℕ → ℝ} {R : ℝ} (ht : ∀ n, 0 ≤ t n) (hR : 0 ≤ R)
    (upper : ∃ C : ℝ, 0 < C ∧ ∀ n, t n ≤ C * R ^ n)
    (lower : ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, c * R ^ n ≤ t n) :
    limsup (fun n : ℕ => t n ^ (1 / (n : ℝ))) atTop = R := by
  obtain ⟨C, hC, hU⟩ := upper
  obtain ⟨c, hc, hL⟩ := lower
  let u := fun n : ℕ => t n ^ (1 / (n : ℝ))
  have ev : ∀ b > R, ∀ᶠ n in atTop, u n < b := by
    intro b hb
    filter_upwards [(root_scale hR hC).eventually (gt_mem_nhds hb)] with n hn
    exact lt_of_le_of_lt (Real.rpow_le_rpow (ht n) (hU n) (by positivity)) hn
  have bu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le ((ev (R + 1) (lt_add_one R)).mono fun _ h => h.le)
  have cu : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le atTop (fun n => Real.rpow_nonneg (ht n) _)
  refine le_antisymm ((limsup_le_iff cu bu).mpr ev) ((le_limsup_iff cu bu).mpr ?_)
  intro b hb
  refine (hL.and_eventually ((root_scale hR hc).eventually (lt_mem_nhds hb))).mono ?_
  rintro n ⟨h, hn⟩
  exact lt_of_lt_of_le hn (Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hR n)) h
    (by positivity))

/-- For a complex matrix we take the norm of the trace, after summing the roots. -/
theorem norm_trace_limsup (A : Matrix ι ι ℂ) :
    limsup (fun n : ℕ => ‖(A ^ n).trace‖ ^ (1 / (n : ℝ))) atTop = radius A := by
  have hr : 0 ≤ radius A := ENNReal.toReal_nonneg
  apply limsup_of_bounds (fun n => norm_nonneg ((A ^ n).trace)) hr _ (trace_frequent A)
  refine ⟨(A.charpoly.roots.card : ℝ) + 1, by positivity, fun n => (trace_upper A n).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (pow_nonneg hr n)

theorem trace_cast (A : Matrix ι ι ℕ) (n : ℕ) :
    ‖(((Nat.castRingHom ℂ).mapMatrix A) ^ n).trace‖ = ((A ^ n).trace : ℝ) := by
  rw [← map_pow]
  change ‖((A ^ n).map (Nat.castRingHom ℂ)).trace‖ = _
  rw [← AddMonoidHom.map_trace]
  exact Complex.norm_natCast _

/-- The root limsup over all positive widths of a finite natural adjacency.
AtTop ignores index zero. The spectral radius on the right is finite by radius_finite. -/
theorem trace_limsup (A : Matrix ι ι ℕ) :
    limsup (fun n : ℕ => ((A ^ n).trace : ℝ) ^ (1 / (n : ℝ))) atTop =
      (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix A)).toReal := by
  simpa only [trace_cast, radius] using norm_trace_limsup ((Nat.castRingHom ℂ).mapMatrix A)

/-- Quantitative form with natural traces. The lower constant is strictly positive. -/
theorem trace_bounds (A : Matrix ι ι ℕ) :
    let B := (Nat.castRingHom ℂ).mapMatrix A
    (∀ n : ℕ, ((A ^ n).trace : ℝ) ≤ (B.charpoly.roots.card : ℝ) * radius B ^ n) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, c * radius B ^ n ≤ ((A ^ n).trace : ℝ)) := by
  dsimp only
  constructor
  · intro n
    rw [← trace_cast]
    exact trace_upper _ _
  · simpa only [trace_cast] using trace_frequent ((Nat.castRingHom ℂ).mapMatrix A)

theorem empty_case [IsEmpty ι] (A : Matrix ι ι ℕ) :
    (∀ n : ℕ, (A ^ n).trace = 0) ∧
    spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix A) = 0 ∧
    limsup (fun n : ℕ => ((A ^ n).trace : ℝ) ^ (1 / (n : ℝ))) atTop = 0 := by
  have h : spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix A) = 0 := by simp
  refine ⟨fun _ => Matrix.trace_eq_zero_of_isEmpty _, h, ?_⟩
  rw [trace_limsup, h, ENNReal.toReal_zero]

theorem nilpotent_case (A : Matrix ι ι ℕ) (h : IsNilpotent A) :
    (∀ n : ℕ, 0 < n → (A ^ n).trace = 0) ∧
    limsup (fun n : ℕ => ((A ^ n).trace : ℝ) ^ (1 / (n : ℝ))) atTop = 0 ∧
    spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix A) = 0 := by
  let B := (Nat.castRingHom ℂ).mapMatrix A
  have hn : IsNilpotent B := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by unfold B; rw [← map_pow, hk, map_zero]⟩
  have tr := (TraceAssembly.nilpotent_case B hn).1
  have hz : ∀ n : ℕ, 0 < n → (A ^ n).trace = 0 := by
    intro n hn'
    have e := trace_cast A n
    rw [tr n hn', norm_zero] at e
    exact_mod_cast e.symm
  have hl : Tendsto (fun n : ℕ => ((A ^ n).trace : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    rw [hz n hn', Nat.cast_zero, Real.zero_rpow (by positivity : 1 / (n : ℝ) ≠ 0)]
  refine ⟨hz, hl.limsup_eq, ?_⟩
  have he := (trace_limsup A).symm.trans hl.limsup_eq
  exact ((ENNReal.toReal_eq_zero_iff _).mp he).resolve_right (radius_finite B)

/-- The same assertion for real, entrywise nonnegative weights. -/
theorem trace_limsup_nonneg (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    limsup (fun n : ℕ => (A ^ n).trace ^ (1 / (n : ℝ))) atTop =
      (spectralRadius ℂ ((algebraMap ℝ ℂ).mapMatrix A)).toReal := by
  have hn (n : ℕ) (i j : ι) : 0 ≤ (A ^ n) i j := by
    induction n generalizing i j with
    | zero =>
      rw [pow_zero, Matrix.one_apply]
      split <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)
  have tr (n : ℕ) : ‖(((algebraMap ℝ ℂ).mapMatrix A) ^ n).trace‖ = (A ^ n).trace := by
    have ht : 0 ≤ (A ^ n).trace := Finset.sum_nonneg fun i _ => hn n i i
    rw [← map_pow]
    change ‖((A ^ n).map (algebraMap ℝ ℂ)).trace‖ = _
    rw [← AddMonoidHom.map_trace]
    change ‖((A ^ n).trace : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  simpa only [tr, radius] using norm_trace_limsup ((algebraMap ℝ ℂ).mapMatrix A)

end P2A.TraceGrowth
