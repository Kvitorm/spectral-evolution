import P2A.WalkGrowth
import P2A.JordanHeight

/-! Nonreset probabilities for the literal scan and the cascade at fixed depth. -/
noncomputable section
namespace P2A.NonresetOrder
open P2A.Core P2A.CriticalLift P2A.LiftChains
open scoped Classical P2A.TopTransport

universe u v
variable {S : Type v} {A : Type u} [Fintype S] [Fintype A]

/-- Sum the product of the single-letter uniform masses over nonreset words.
The positions are in consumption order. -/
def probability (m : Machine S A) (k : ℕ) : ℝ :=
  ∑ _w ∈ (Finset.univ.filter fun w : Word A ⟨k⟩ => ¬ m.resets w),
    ∏ _i : Fin k, (1 / (Fintype.card A : ℝ))

theorem fraction (m : Machine S A) (k : ℕ) :
    probability m k = (m.nonresetCount ⟨k⟩ : ℝ) / (Fintype.card A : ℝ)^k := by
  simp [probability, Machine.nonresetCount, div_eq_mul_inv]

/-- Free endpoints count surviving ordered initial pairs. Bound their
multiplicity before normalizing, without assuming a word-to-path bijection. -/
theorem machine_order [DecidableEq S] (m : Machine S A) (p : 0 < rho m.pairGraph) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c * (k : ℝ)^(maximum m.pairGraph - 1) *
        (rho m.pairGraph / (Fintype.card A : ℝ))^k ≤ probability m k ∧
      probability m k ≤ C * (k : ℝ)^(maximum m.pairGraph - 1) *
        (rho m.pairGraph / (Fintype.card A : ℝ))^k := by
  let d := Fintype.card S * (Fintype.card S - 1)
  let e := maximum m.pairGraph - 1
  let r := rho m.pairGraph
  obtain ⟨l, hl, low⟩ := WalkGrowth.lower m.pairGraph p
  obtain ⟨u, hu, up⟩ := WalkGrowth.upper m.pairGraph p
  have hd : 0 < (d : ℝ) + 1 := by positivity
  refine ⟨l / (d + 1 : ℝ), u * 2^e, div_pos hl hd, by positivity, ?_⟩
  intro k hk
  let a := (m.nonresetCount ⟨k⟩ : ℝ)
  let T := WalkGrowth.total m.pairGraph k
  have cast_total : T = ((∑ i, ∑ j, (m.pairGraph.adj ^ k) i j : ℕ) : ℝ) := by
    simp only [T, WalkGrowth.total, Nat.cast_sum]
  obtain ⟨small, large⟩ := Walks.path_bounds m ⟨k⟩
  have aT : a ≤ T := by
    rw [cast_total]
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans small)
  have Ta : T ≤ (d + 1 : ℝ) * a := by
    rw [cast_total]
    refine le_trans (Nat.cast_le (α := ℝ) |>.mpr large) ?_
    change ((d * m.nonresetCount ⟨k⟩ : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  have rp : 0 ≤ r^k := pow_nonneg p.le _
  have x : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  have lower : l / (d + 1 : ℝ) * (k : ℝ)^e * r^k ≤ a := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm a]
    refine le_trans ?_ ((low k).trans Ta)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (k : ℝ) ≤ k + 1) e) hl.le) rp
  have upper : a ≤ u * 2^e * (k : ℝ)^e * r^k := by
    refine le_trans (aT.trans (up k)) ?_
    rw [mul_assoc u (2^e), ← mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith : (k : ℝ) + 1 ≤ 2 * k) e) hu.le) rp
  rw [fraction, div_pow, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right lower (by positivity),
    div_le_div_of_nonneg_right upper (by positivity)⟩

variable [DecidableEq A] (f : Rule A)
local notation "R₁" => rho (Iterate.Q f ⟨1⟩ (by decide))
local notation "b" => (Fintype.card A : ℝ)
variable (t : Depth) (ht : 0 < t.val)
local notation "Q" => (Iterate.Q f t ht)
local notation "hₜ" => JordanHeight.index (JordanHeight.shift Q)

/-- The literal full-boundary observable uses the complex Jordan index of
its own adjacency. The exponential base refers to the one-step graph. -/
theorem literal (p : 0 < R₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c * (k : ℝ)^(hₜ - 1) * (R₁ / b)^k ≤ probability (Iterate.scan f t ht) k ∧
      probability (Iterate.scan f t ht) k ≤ C * (k : ℝ)^(hₜ - 1) * (R₁ / b)^k := by
  have r : rho Q = R₁ := RingGrowth.rho_eq_one f t ht
  obtain ⟨hi, hm⟩ := JordanHeight.actual f p t ht
  have e : maximum Q = hₜ := hm.trans hi.symm
  rw [← e, ← r]
  exact machine_order (Iterate.scan f t ht) (p.trans_eq r.symm)

/-- On the stack pair graph the same order holds, with its own constants.
No equality of the two finite-length probabilities is required. -/
theorem stack (p : 0 < R₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ k : ℕ, 0 < k →
      c * (k : ℝ)^(hₜ - 1) * (R₁ / b)^k ≤ probability (Cascade.machine f t) k ∧
      probability (Cascade.machine f t) k ≤ C * (k : ℝ)^(hₜ - 1) * (R₁ / b)^k := by
  have r := IntervalRadius.stack_one f t ht
  have e : maximum (Cascade.machine f t).pairGraph = hₜ :=
    (ChainRate.at_pos f t.val ht).symm.trans (JordanHeight.actual f p t ht).1.symm
  rw [← e, ← r]
  exact machine_order (Cascade.machine f t) (p.trans_eq r.symm)

/-- A nonreset event has mass at most one, even for the empty word. -/
theorem le_one {B : Type u} [Fintype B] (m : Machine S B) (k : ℕ) :
    probability m k ≤ 1 := by
  have bp : 0 < (Fintype.card B : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr m.symbols)
  have size : m.nonresetCount ⟨k⟩ ≤ Fintype.card B ^ k := by
    unfold Machine.nonresetCount
    apply le_trans (Finset.card_le_univ _)
    simp [Word, Fintype.card_fun]
  rw [fraction, div_le_iff₀ (pow_pos bp k), one_mul]
  exact_mod_cast size

/-- At full radius any positive polynomial degree contradicts bounded
probability. Positive radius separately rules out index zero. -/
theorem full_radius (full : R₁ = b) : hₜ = 1 := by
  have bp : 0 < b := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) f.alphabet)
  have p : 0 < R₁ := full.symm ▸ bp
  have r : rho Q = R₁ := RingGrowth.rho_eq_one f t ht
  have pos : 0 < hₜ := by
    rw [JordanHeight.height Q (p.trans_eq r.symm)]
    exact WalkGrowth.height_pos Q (p.trans_eq r.symm)
  obtain ⟨c, C, hc, _, bounds⟩ := literal f t ht p
  by_contra ne
  have deg : 1 ≤ hₜ - 1 := by omega
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / c)
  have hn0 : 0 < (n : ℝ) := (one_div_pos.mpr hc).trans hn
  have nk : 1 ≤ n := Nat.cast_pos.mp hn0
  have growth : (n : ℝ) ≤ (n : ℝ)^(hₜ - 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast nk : (1 : ℝ) ≤ n) deg
  have h := (bounds n nk).1.trans (le_one (Iterate.scan f t ht) n)
  rw [full, div_self bp.ne', one_pow, mul_one] at h
  have big : 1 < c * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hn
  exact big.not_ge ((mul_le_mul_of_nonneg_left growth hc.le).trans h)

end P2A.NonresetOrder
