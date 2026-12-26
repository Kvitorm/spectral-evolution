import P2A.TraceGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Transfer the root limsup of a natural matrix trace to comparable losses.
Only positive widths are constrained. -/

open Filter Matrix

namespace P2A.RadiusTransfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fixed positive comparison constants preserve the real root limsup.
The pointwise upper bound also gives exact vanishing in the zero-radius case. -/
theorem compare_trace (Q : Matrix ι ι ℕ) (X : ℕ → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (lo : ∀ n : ℕ, 0 < n → ((Q ^ n).trace : ℝ) ≤ a * X n)
    (hi : ∀ n : ℕ, 0 < n → X n ≤ b * ((Q ^ n).trace : ℝ)) :
    let R := (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix Q)).toReal
    limsup (fun n : ℕ => X n ^ (1 / (n : ℝ))) atTop = R ∧
      (R = 0 → ∀ n : ℕ, 0 < n → X n = 0) := by
  intro R
  let B := (Nat.castRingHom ℂ).mapMatrix Q
  let m : ℝ := B.charpoly.roots.card
  have hR : 0 ≤ R := ENNReal.toReal_nonneg
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨upper, c, hc, lower⟩ := TraceGrowth.trace_bounds Q
  have pos (n : ℕ) (hn : 0 < n) : 0 ≤ X n :=
    nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (lo n hn)) ha
  have bound (n : ℕ) (hn : 0 < n) : X n ≤ b * (m * R ^ n) :=
    (hi n hn).trans (mul_le_mul_of_nonneg_left (upper n) hb.le)
  constructor
  · let Y := fun n : ℕ => if 0 < n then X n else 0
    have eq : ∀ᶠ n : ℕ in atTop, X n ^ (1 / (n : ℝ)) = Y n ^ (1 / (n : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simp only [Y, if_pos hn]
    refine (limsup_congr eq).trans (TraceGrowth.limsup_of_bounds (t := Y) ?_ hR ?_ ?_)
    · intro n
      unfold Y
      split
      · exact pos n ‹0 < n›
      · exact le_rfl
    · refine ⟨b * (m + 1), by positivity, fun n => ?_⟩
      unfold Y
      split
      · rw [mul_assoc]
        exact (bound n ‹0 < n›).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (lt_add_one m).le (pow_nonneg hR n)) hb.le)
      · positivity
    · refine ⟨c / a, div_pos hc ha, ?_⟩
      refine (lower.and_eventually (eventually_gt_atTop (0 : ℕ))).mono ?_
      rintro n ⟨h, hn⟩
      rw [show Y n = X n from if_pos hn, div_mul_eq_mul_div, div_le_iff₀' ha]
      exact h.trans (lo n hn)
  · intro h n hn
    have hu := bound n hn
    rw [h, zero_pow hn.ne', mul_zero, mul_zero] at hu
    exact le_antisymm hu (pos n hn)

/-- Analytic fixed-depth transfer. Nonnegativity at positive widths follows from
the comparisons and the natural trace. No value at width zero is prescribed. -/
theorem transfer (Q : Matrix ι ι ℕ) (C G L : ℕ → ℝ) (K D : ℝ)
    (hK : 0 < K) (hD : 0 < D)
    (traceC : ∀ n : ℕ, 0 < n → C n = ((Q ^ n).trace : ℝ))
    (gc : ∀ n : ℕ, 0 < n → 2 * G n ≤ C n)
    (cg : ∀ n : ℕ, 0 < n → C n ≤ K * G n)
    (gl : ∀ n : ℕ, 0 < n → 2 * G n ≤ L n)
    (lg : ∀ n : ℕ, 0 < n → L n ≤ D * G n) :
    let R := (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix Q)).toReal
    limsup (fun n : ℕ => C n ^ (1 / (n : ℝ))) atTop = R ∧
    limsup (fun n : ℕ => G n ^ (1 / (n : ℝ))) atTop = R ∧
    limsup (fun n : ℕ => L n ^ (1 / (n : ℝ))) atTop = R ∧
    (R = 0 → ∀ n : ℕ, 0 < n → C n = 0 ∧ G n = 0 ∧ L n = 0) := by
  have g0 (n : ℕ) (hn : 0 < n) : 0 ≤ G n := by
    have hc : 0 ≤ C n := (traceC n hn).symm ▸ Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_right (hc.trans (cg n hn)) hK
  have gt (n : ℕ) (hn : 0 < n) : G n ≤ ((Q ^ n).trace : ℝ) := by
    rw [← traceC n hn]
    linarith only [g0 n hn, gc n hn]
  have tg (n : ℕ) (hn : 0 < n) : ((Q ^ n).trace : ℝ) ≤ K * G n := by
    rw [← traceC n hn]
    exact cg n hn
  obtain ⟨cLim, cZero⟩ := compare_trace Q C 1 1 one_pos one_pos
    (fun n hn => by rw [traceC n hn, one_mul]) (fun n hn => by rw [traceC n hn, one_mul])
  obtain ⟨gLim, gZero⟩ := compare_trace Q G K 1 hK one_pos tg
    (fun n hn => by rw [one_mul]; exact gt n hn)
  obtain ⟨lLim, lZero⟩ := compare_trace Q L K D hK hD
    (fun n hn => (tg n hn).trans (mul_le_mul_of_nonneg_left
      (by linarith only [g0 n hn, gl n hn] : G n ≤ L n) hK.le))
    (fun n hn => (lg n hn).trans (mul_le_mul_of_nonneg_left (gt n hn) hD.le))
  exact ⟨cLim, gLim, lLim, fun h n hn => ⟨cZero h n hn, gZero h n hn, lZero h n hn⟩⟩

/-- Fixed-depth interface for a natural cap M^t. -/
theorem transfer_cap (Q : Matrix ι ι ℕ) (C G L : ℕ → ℝ) (M t : ℕ)
    (hM : 1 < M) (ht : 0 < t)
    (traceC : ∀ n : ℕ, 0 < n → C n = ((Q ^ n).trace : ℝ))
    (gc : ∀ n : ℕ, 0 < n → 2 * G n ≤ C n)
    (cg : ∀ n : ℕ, 0 < n → C n ≤ (M : ℝ) ^ t * G n)
    (gl : ∀ n : ℕ, 0 < n → 2 * G n ≤ L n)
    (lg : ∀ n : ℕ, 0 < n → L n ≤ 2 * Real.logb 2 ((M : ℝ) ^ t) * G n) :
    let R := (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix Q)).toReal
    limsup (fun n : ℕ => C n ^ (1 / (n : ℝ))) atTop = R ∧
    limsup (fun n : ℕ => G n ^ (1 / (n : ℝ))) atTop = R ∧
    limsup (fun n : ℕ => L n ^ (1 / (n : ℝ))) atTop = R ∧
    (R = 0 → ∀ n : ℕ, 0 < n → C n = 0 ∧ G n = 0 ∧ L n = 0) := by
  have hk : 1 < (M : ℝ) ^ t := one_lt_pow₀ (by exact_mod_cast hM) ht.ne'
  exact transfer Q C G L _ _ (zero_lt_one.trans hk)
    (mul_pos (by norm_num) (Real.logb_pos (by norm_num) hk)) traceC gc cg gl lg

end P2A.RadiusTransfer
