import P2A.AvoidanceIteration

/-! Geometric decay relative to the positive eigenvalue, with natural division
in the block estimate. The rate need not be optimal. -/
namespace P2A.AvoidanceRate

/-- Losing one extra block absorbs every possible remainder, even at zero. -/
theorem geometric_bound {f : ℕ → ℝ} {L : ℕ} {δ C s : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hd : δ < 1) (hC : 0 < C) (hs : 0 < s)
    (h : ∀ n : ℕ, f n ≤ C * ((1 - δ) ^ (n / L) * s ^ n)) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < s ∧ ∀ n : ℕ, f n ≤ K * θ ^ n := by
  have hp : 0 < (L : ℝ) := by exact_mod_cast hL
  have h1 : 1 ≤ (L : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hL)
  have ha : 0 < 1 - δ := sub_pos.mpr hd
  let r := 1 - δ / (L : ℝ)
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hp).mpr (hd.trans_le h1))
  have hu : r < 1 := sub_lt_self _ (div_pos hδ hp)
  have block : 1 - δ ≤ r ^ L := by
    have aux (m : ℕ) : 1 - (m : ℝ) * (δ / L) ≤ r ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ]
        apply le_trans _ (mul_le_mul_of_nonneg_right ih hr.le)
        have hsq : 0 ≤ (m : ℝ) * (δ / L) ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        calc
          _ ≤ 1 - ((m : ℝ) + 1) * (δ / L) + m * (δ / L) ^ 2 := le_add_of_nonneg_right hsq
          _ = _ := by unfold r; ring
    have cancel : (L : ℝ) * (δ / L) = δ := by rw [mul_comm, div_mul_cancel₀ _ hp.ne']
    simpa only [cancel] using aux L
  refine ⟨C / (1 - δ), r * s, div_pos hC ha, mul_pos hr hs,
    mul_lt_of_lt_one_left hs hu, ?_⟩
  intro n
  have len : n ≤ L * (n / L + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have eq := Nat.mod_add_div n L
    have lt := Nat.mod_lt n hL
    omega
  have est : (1 - δ) ^ (n / L + 1) ≤ r ^ n := by
    apply (pow_le_pow_left₀ ha.le block _).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr.le hu.le len
  apply (h n).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_pow]
  calc
    _ = C * ((1 - δ) ^ (n / L + 1) * s ^ n) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right est (pow_pos hs n).le) hC.le

open P2A.Core P2A.LabelCounts Matrix
open scoped Matrix.Norms.Operator
universe u v w
variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (label : E → A) [DecidableEq V] [DecidableEq A]
local notation "R[" M "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) M

/-- Distinct scan names missing the admissible block have a strictly smaller
geometric base than the positive right eigenvalue. Spatial words reverse the scan. -/
theorem avoiding_names (hc : G.cyclic Set.univ) {k : ℕ} (a : Word A ⟨k⟩)
    (hk : 0 < k) (ha : a ∈ language G label k)
    {s : ℝ} {v : V → ℝ} (hs : 0 < s) (hv : ∀ x, 0 < v x) (he : R[G.adj] *ᵥ v = s • v) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < s ∧ ∀ n : ℕ,
      (((language G label n).filter fun w =>
        ¬ List.IsInfix (List.ofFn a) (List.ofFn w)).card : ℝ) ≤ K * θ ^ n := by
  obtain ⟨L,hL,δ,hδ,hd,h⟩ :=
    P2A.AvoidanceIteration.uniform_iteration G label a hc hk ha
  obtain ⟨_,C,hC,b⟩ := h s v hs hv he
  exact geometric_bound hL hδ hd hC hs b

end P2A.AvoidanceRate
