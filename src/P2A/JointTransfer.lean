import P2A.Defect
import P2A.BinTransfer
import Mathlib.Analysis.SpecificLimits.Basic

open Finset Filter Asymptotics
open P2A.Core P2A.Core.Fib P2A.BinTransfer P2A.Defect

/-! Signed additivity errors on a fixed horizon of a family of finite maps. -/
namespace P2A.JointTransfer

universe u

theorem telescope (a : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    a T - (T : ℝ) * a 1 = ∑ k ∈ Ico 1 T, (a (k+1) - a k - a 1) := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ico_succ_top ht, ← ih, Nat.cast_succ]
    ring

variable {X : ℕ → Type u} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    (g : ∀ n, X n → X n) {M T : ℕ} {ρ : ℝ}

noncomputable def mass (T n : ℕ) : ℝ :=
  ∑ k ∈ Ico 1 T, (exceptions (g n) ⟨k⟩ : ℝ)

noncomputable def jError (M T n : ℕ) : ℝ :=
  J (g n) M ⟨T⟩ - (T : ℝ) * J (g n) M ⟨1⟩

/-- Both constants are positive even when the index interval is empty. -/
theorem joint_bounds (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T) (n : ℕ) :
    0 < (M : ℝ)⁻¹ ∧ 0 < (M : ℝ)^2 * ((M : ℝ)^(2*T) + 3) ∧
    (M : ℝ)⁻¹ * mass g T n ≤ jError g M T n ∧
    jError g M T n ≤ (M : ℝ)^2 * ((M : ℝ)^(2*T) + 3) * mass g T n := by
  have m : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from le_trans (by decide) (cap n).1)
  have p : (0 : ℝ) < M := zero_lt_one.trans_le m
  refine ⟨inv_pos.mpr p, by positivity, ?_⟩
  have eq : jError g M T n =
      ∑ k ∈ Ico 1 T, (J (g n) M ⟨k+1⟩ - J (g n) M ⟨k⟩ - J (g n) M ⟨1⟩) :=
    telescope (fun k => J (g n) M ⟨k⟩) hT
  rw [eq, mass, mul_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro k hk
    rw [mul_comm, ← div_eq_mul_inv]
    exact (defect_bounds (g n) (cap n) (mem_Ico.mp hk).1).1
  · apply sum_le_sum
    intro k hk
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    refine (defect_bounds (g n) (cap n) lo).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_right₀ m (Nat.mul_le_mul_left 2 hi.le)) le_rfl)
      (sq_nonneg _)) (Nat.cast_nonneg _)

theorem comparisons (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T) :
    (jError g M T =O[atTop] mass g T) ∧ (mass g T =O[atTop] jError g M T) ∧
    ∀ k : ℕ, 1 ≤ k → k < T →
      (fun n => (exceptions (g n) ⟨k⟩ : ℝ)) =O[atTop] jError g M T := by
  have nn (n : ℕ) : 0 ≤ mass g T n := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have pos (n : ℕ) : 0 ≤ jError g M T n := by
    obtain ⟨p, _, l, _⟩ := joint_bounds g cap hT n
    exact (mul_nonneg p.le (nn n)).trans l
  have bound (n : ℕ) : mass g T n ≤ (M : ℝ) * jError g M T n :=
    (inv_mul_le_iff₀ (inv_pos.mp (joint_bounds g cap hT n).1)).mp
      (joint_bounds g cap hT n).2.2.1
  refine ⟨isBigO_of_le' (c := (M : ℝ)^2 * ((M : ℝ)^(2*T) + 3)) _ ?_,
    isBigO_of_le' (c := (M : ℝ)) _ ?_, ?_⟩
  · intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pos n), abs_of_nonneg (nn n)]
    exact (joint_bounds g cap hT n).2.2.2
  · intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (nn n), abs_of_nonneg (pos n)]
    exact bound n
  · intro k lo hi
    apply isBigO_of_le' (c := (M : ℝ))
    intro n
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (pos n)]
    exact (single_le_sum (f := fun i => (exceptions (g n) ⟨i⟩ : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_Ico.mpr ⟨lo, hi⟩)).trans (bound n)

theorem exceptions_iff (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T) (_hρ : 0 < ρ) :
    (jError g M T =o[atTop] (fun n : ℕ => ρ ^ n)) ↔
    ∀ k : ℕ, 1 ≤ k → k < T →
      (fun n => (exceptions (g n) ⟨k⟩ : ℝ)) =o[atTop] (fun n : ℕ => ρ ^ n) := by
  obtain ⟨upper, _, individual⟩ := comparisons g cap hT
  refine ⟨fun hj k hk lt => (individual k hk lt).trans_isLittleO hj, ?_⟩
  intro each
  apply upper.trans_isLittleO
  unfold mass
  generalize hs : Ico 1 T = s
  have sub : s ⊆ Ico 1 T := hs ▸ Subset.rfl
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using (isLittleO_zero (E' := ℝ) (fun n : ℕ => ρ ^ n) atTop)
  | @insert i s hi ih =>
    obtain ⟨lo, lt⟩ := mem_Ico.mp (sub (mem_insert_self i s))
    simpa only [sum_insert hi] using
      (each i lo lt).add (ih (fun _ hk => sub (mem_insert_of_mem hk)))

/-- The coefficient is finite and independent of width and of the selected depth. -/
theorem statistic_bound (cap : ∀ n, hasCap (g n) M) (φ : ℕ → ℝ) {r : ℕ}
    (hr : 1 ≤ r) (rt : r ≤ T) (n : ℕ) :
    |statError g r φ n| ≤ (∑ i ∈ Ico 1 T, statBound M i φ) * mass g T n := by
  let a := fun k : ℕ => centered (g n) ⟨k⟩ φ
  let B := ∑ i ∈ Ico 1 T, statBound M i φ
  have bpos : 0 ≤ B := sum_nonneg fun i _ => statBound_nonneg M i φ
  have sub : Ico 1 r ⊆ Ico 1 T := by
    intro i hi
    obtain ⟨lo, lt⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨lo, lt.trans_le rt⟩
  change |a r - (r : ℝ) * a 1| ≤ B * mass g T n
  rw [telescope a hr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Ico 1 r, B * (exceptions (g n) ⟨i⟩ : ℝ) := by
      apply sum_le_sum
      intro i hi
      refine (centered_bound (g n) (cap n) (mem_Ico.mp hi).1 φ).trans ?_
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (f := fun j => statBound M j φ)
          (fun j _ => statBound_nonneg M j φ) (sub hi)) (Nat.cast_nonneg _)
    _ ≤ B * mass g T n := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _)) bpos

theorem statistic_bigO (cap : ∀ n, hasCap (g n) M) (φ : ℕ → ℝ) {r : ℕ}
    (hr : 1 ≤ r) (rt : r ≤ T) :
    statError g r φ =O[atTop] mass g T := by
  apply isBigO_of_le' (c := ∑ i ∈ Ico 1 T, statBound M i φ)
  intro n
  have h : 0 ≤ mass g T n := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h]
  exact statistic_bound g cap φ hr rt n

theorem j_linear (M T : ℕ) :
    jError g M T = fun n =>
      statError g T (fun a => ((a * (a-1) : ℕ) : ℝ)) n -
      2 * (M : ℝ) * statError g T (fun a => if a = 0 then 1 else 0) n := by
  funext n
  simp only [jError, J, statError, as_collisions, as_deficit]
  ring

theorem joint_iff (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T) (_hρ : 0 < ρ) :
    (((fun n => (collisions (g n) ⟨T⟩ : ℝ) - (T : ℝ) * (collisions (g n) ⟨1⟩ : ℝ))
      =o[atTop] (fun n : ℕ => ρ ^ n)) ∧
     ((fun n => (deficit (g n) ⟨T⟩ : ℝ) - (T : ℝ) * (deficit (g n) ⟨1⟩ : ℝ))
      =o[atTop] (fun n : ℕ => ρ ^ n))) ↔
    jError g M T =o[atTop] (fun n : ℕ => ρ ^ n) := by
  constructor
  · rintro ⟨hc, hd⟩
    rw [j_linear]
    simpa only [statError, as_collisions, as_deficit] using hc.sub (hd.const_mul_left (2 * (M : ℝ)))
  · intro hj
    have sm := (comparisons g cap hT).2.1.trans_isLittleO hj
    have test (φ : ℕ → ℝ) := (statistic_bigO g cap φ hT le_rfl).trans_isLittleO sm
    constructor
    · simpa only [← as_collisions] using test (fun a => ((a * (a-1) : ℕ) : ℝ))
    · simpa only [← as_deficit] using test (fun a => if a = 0 then 1 else 0)

/-- Uniformize the finitely many exception rates, including an empty family. -/
theorem mass_rate (T : ℕ) (hρ : 0 < ρ)
    (each : (∀ k : ℕ, 1 ≤ k → k < T → ∃ b : ℝ, 0 < b ∧ b < ρ ∧
      (fun n => (exceptions (g n) ⟨k⟩ : ℝ)) =O[atTop] (fun n : ℕ => b ^ n))) :
    ∃ θ : ℝ, 0 < θ ∧ θ < ρ ∧ mass g T =O[atTop] (fun n : ℕ => θ ^ n) := by
  obtain ⟨θ, K, N, hp, lt, _, all⟩ := uniform_rates (Ico 1 T)
    (fun k n => (exceptions (g n) ⟨k⟩ : ℝ)) ρ hρ
    (fun k hk => each k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)
  refine ⟨θ, hp, lt, IsBigO.of_bound (((Ico 1 T).card : ℝ) * K) ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hp n), mass]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k ∈ Ico 1 T, K * θ ^ n := sum_le_sum fun k hk => all k hk n hn
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_assoc]

/-- Separate smaller exponentials suffice in either direction. -/
theorem exponential_iff (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T) (hρ : 0 < ρ) :
    (∀ k : ℕ, 1 ≤ k → k < T → ∃ b : ℝ, 0 < b ∧ b < ρ ∧
      (fun n => (exceptions (g n) ⟨k⟩ : ℝ)) =O[atTop] (fun n : ℕ => b ^ n)) ↔
    (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∃ b : ℝ, 0 < b ∧ b < ρ ∧
      binError g r a =O[atTop] (fun n : ℕ => b ^ n)) := by
  constructor
  · intro each
    obtain ⟨θ, pos, lt, h⟩ := mass_rate g T hρ each
    apply (bins_iff_stats g cap T ρ hρ).mpr
    exact fun φ r hr rt => ⟨θ, pos, lt, (statistic_bigO g cap φ hr rt).trans h⟩
  · intro each
    obtain ⟨θ, pos, lt, both⟩ := loss_bounds g cap T ρ hρ (fun r hr rt a _ => each r hr rt a)
    obtain ⟨hd, hc⟩ := both T hT le_rfl
    have hj : jError g M T =O[atTop] (fun n : ℕ => θ ^ n) := by
      rw [j_linear]
      simpa only [statError, as_collisions, as_deficit] using hc.sub (hd.const_mul_left (2 * (M : ℝ)))
    exact fun k lo hi => ⟨θ, pos, lt, ((comparisons g cap hT).2.2 k lo hi).trans hj⟩

/-- One base, coefficient and threshold work even for unbounded bin indices. -/
theorem uniform_iff (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T) (hρ : 0 < ρ) :
    (∀ k : ℕ, 1 ≤ k → k < T → ∃ b : ℝ, 0 < b ∧ b < ρ ∧
      (fun n => (exceptions (g n) ⟨k⟩ : ℝ)) =O[atTop] (fun n : ℕ => b ^ n)) ↔
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < ρ ∧ 0 ≤ K ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∀ n ≥ N, |binError g r a n| ≤ K * θ ^ n := by
  rw [exponential_iff g cap hT hρ]
  constructor
  · intro bins
    obtain ⟨θ, K, N, pos, lt, hK, finite, _⟩ := BinTransfer.transfer g cap T ρ hρ
      (fun r hr rt a _ => bins r hr rt a)
    refine ⟨θ, K, N, pos, lt, hK, ?_⟩
    intro r hr rt a n hn
    rcases le_or_gt a (M ^ T) with ha | ha
    · exact finite r hr rt a ha n hn
    · rw [binError, above_cap (g n) (cap n) rt ha, above_cap (g n) (cap n) hT ha,
        mul_zero, sub_zero, abs_zero]
      exact mul_nonneg hK (pow_pos pos _).le
  · rintro ⟨θ, K, N, pos, lt, _, all⟩ r hr rt a
    refine ⟨θ, pos, lt, IsBigO.of_bound K ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos pos n)] using all r hr rt a n hn

/-- The real signed error is an integer, including the centering at one. -/
theorem integral_bin (r a n : ℕ) : ∃ z : ℤ, binError g r a n = (z : ℝ) := by
  let b := fun k : ℕ => ∑ y : X n,
    ((if size (g n) ⟨k⟩ y = a then (1 : ℤ) else 0) - (if 1 = a then (1 : ℤ) else 0))
  refine ⟨b r - (r : ℤ) * b 1, ?_⟩
  simp only [binError, centeredBin, centered, b, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- At unit scale all depths and bins become exact simultaneously. -/
theorem eventual_zero (cap : ∀ n, hasCap (g n) M) (hT : 1 ≤ T)
    (bins : (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      binError g r a =O[atTop] (fun n : ℕ => b ^ n))) :
    ∀ᶠ n in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, binError g r a n = 0 := by
  obtain ⟨θ, K, N, pos, lt, _, all⟩ := (uniform_iff g cap hT zero_lt_one).mp
    ((exponential_iff g cap hT zero_lt_one).mpr bins)
  have lim : Tendsto (fun n : ℕ => K * θ ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt)
  filter_upwards [eventually_ge_atTop N, lim.eventually (eventually_lt_nhds zero_lt_one)]
    with n hn small
  intro r hr rt a
  have bound := (all r hr rt a n hn).trans_lt small
  obtain ⟨z, eq⟩ := integral_bin g r a n
  rw [eq, ← Int.cast_abs] at bound
  have h : |z| < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by simpa using bound)
  rw [eq, show z = 0 from by have := abs_lt.mp h; omega, Int.cast_zero]

/-- Padding width zero by width one preserves the actual index on every positive width. -/
def ringFamily {A : Type u} [Fintype A] (f : Rule A) (n : ℕ) :
    RingConfig A ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩ →
    RingConfig A ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩ :=
  f.onRing _

theorem ring_joint {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
    (cap : ∀ w : Width, hasCap (f.onRing w) M) (hT : 1 ≤ T) (hρ : 0 < ρ) :
    (((fun n => (collisions (ringFamily f n) ⟨T⟩ : ℝ) - (T : ℝ) * (collisions (ringFamily f n) ⟨1⟩ : ℝ))
      =o[atTop] (fun n : ℕ => ρ ^ n)) ∧
     ((fun n => (deficit (ringFamily f n) ⟨T⟩ : ℝ) - (T : ℝ) * (deficit (ringFamily f n) ⟨1⟩ : ℝ))
      =o[atTop] (fun n : ℕ => ρ ^ n))) ↔
    jError (ringFamily f) M T =o[atTop] (fun n : ℕ => ρ ^ n) :=
  joint_iff (ringFamily f) (M := M) (fun n => cap ⟨max n 1,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩) hT hρ

end P2A.JointTransfer
