import P2A.Core
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter
open scoped ENat

/-! A fixed cut and a fixed scan depth. The word is in spatial order.
The reset predicate acts on this word from right to left. -/
namespace P2A.SourceTail

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {C K θ h : ℝ}

/-- The union estimate even allows coverage only modulo null sets. -/
theorem cylinder_bound {W : Type*} {k : ℕ} (bad : Set Ω) (cyl : W → Set Ω)
    (avoid : Finset W) (hK : 0 ≤ K)
    (cover : ∀ᵐ x ∂μ, x ∈ bad → ∃ w ∈ avoid, x ∈ cyl w)
    (count : (avoid.card : ℝ) ≤ C * θ ^ k)
    (cut : ∀ w ∈ avoid, μ.real (cyl w) ≤ K * Real.exp (-(k : ℝ) * h)) :
    μ.real bad ≤ C * K * (θ * Real.exp (-h)) ^ k := by
  have sub : bad ≤ᶠ[ae μ] (⋃ w ∈ avoid, cyl w) := by
    filter_upwards [cover] with x hx
    intro hbad
    obtain ⟨w, hw, hwx⟩ := hx hbad
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hwx⟩
  calc
    μ.real bad ≤ μ.real (⋃ w ∈ avoid, cyl w) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)
    _ ≤ ∑ w ∈ avoid, μ.real (cyl w) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ avoid, K * Real.exp (-(k : ℝ) * h) := Finset.sum_le_sum cut
    _ = (avoid.card : ℝ) * (K * Real.exp (-(k : ℝ) * h)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * θ ^ k * (K * Real.exp (-(k : ℝ) * h)) :=
      mul_le_mul_of_nonneg_right count (mul_nonneg hK (Real.exp_pos _).le)
    _ = C * K * (θ * Real.exp (-h)) ^ k := by
      rw [neg_mul, ← mul_neg, Real.exp_nat_mul, mul_pow]
      ring

variable {z : Ω → Core.Line A} {m : ℤ} {R : ∀ k : ℕ, Core.Word A ⟨k⟩ → Prop}
variable {adm : ∀ k : ℕ, Core.Word A ⟨k⟩ → Prop}
variable {avoid : ∀ k : ℕ, Finset (Core.Word A ⟨k⟩)}

/-- The observation at m, through m+k-1 inclusive. -/
def block (z : Ω → Core.Line A) (m : ℤ) (k : ℕ) (x : Ω) : Core.Word A ⟨k⟩ :=
  fun i => z x (m + (i.val : ℤ))

/-- Minimum over positive lengths only. -/
noncomputable def wait (z : Ω → Core.Line A) (m : ℤ)
    (R : ∀ k : ℕ, Core.Word A ⟨k⟩ → Prop) (x : Ω) : ℕ∞ := by
  classical
  exact if e : ∃ j, 0 < j ∧ R j (block z m j x) then ↑(Nat.find e) else ⊤

omit [MeasurableSpace Ω] in
theorem wait_le_iff
    (persist : ∀ x i j, 0 < i → i ≤ j → R i (block z m i x) → R j (block z m j x))
    (x : Ω) (k : ℕ) :
    wait z m R x ≤ (k : ℕ∞) ↔ 0 < k ∧ R k (block z m k x) := by
  classical
  unfold wait
  split
  next e =>
    rw [ENat.coe_le_coe]
    exact ⟨fun l => ⟨lt_of_lt_of_le (Nat.find_spec e).1 l,
      persist x _ _ (Nat.find_spec e).1 l (Nat.find_spec e).2⟩, Nat.find_min' e⟩
  next e =>
    exact ⟨fun l => ((ENat.coe_lt_top k).not_ge l).elim, fun p => (e ⟨k, p⟩).elim⟩

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [IsProbabilityMeasure μ] in
/-- Length zero has full failure mass. At positive lengths, nonreset
admissible words belong to the supplied finite avoidance family. -/
theorem observed_cover
    (obs : ∀ i, Measurable fun x => z x i)
    (persist : ∀ x i j, 0 < i → i ≤ j → R i (block z m i x) → R j (block z m j x))
    (support : ∀ k, 0 < k → ∀ᵐ x ∂μ, adm k (block z m k x))
    (miss : ∀ k, 0 < k → ∀ w, adm k w → ¬R k w → w ∈ avoid k) :
    {x | (↑(0 : ℕ) : ℕ∞) < wait z m R x} = Set.univ ∧
    (∀ k : ℕ, MeasurableSet {x | (k : ℕ∞) < wait z m R x}) ∧
    (∀ k : ℕ, 0 < k → ∀ᵐ x ∂μ, (k : ℕ∞) < wait z m R x →
      ∃ w ∈ avoid k, block z m k x = w) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact lt_of_not_ge fun l => (Nat.lt_irrefl 0) ((wait_le_iff persist x 0).mp l).1
  · intro k
    have mb : Measurable (block z m k) := measurable_pi_lambda _ fun i => obs _
    have eq : {x | (k : ℕ∞) < wait z m R x} =
        block z m k ⁻¹' {w | ¬ (0 < k ∧ R k w)} := by
      ext x
      exact not_le.symm.trans (not_congr (wait_le_iff persist x k))
    rw [eq]
    exact (Set.to_countable _).measurableSet.preimage mb
  · intro k hk
    filter_upwards [support k hk] with x hx
    intro fail
    exact ⟨_, miss k hk _ hx (fun hr => fail.not_ge ((wait_le_iff persist x k).mpr ⟨hk, hr⟩)), rfl⟩

variable {T : Ω → ℕ∞}

theorem tilted_ratio (hθ : 0 < θ) {a : ℝ} (ha : a < h - Real.log θ) :
    Real.exp a * (θ * Real.exp (-h)) < 1 := by
  calc
    _ = Real.exp (a + (Real.log θ + -h)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hθ]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)

/-- The finitely many small lengths need no geometric premise at zero.
Infinity is treated as a separate event. -/
theorem finite_and_summable (hθ : 0 < θ) (gap : θ < Real.exp h)
    (tail : ∀ k : ℕ, 0 < k → μ.real {x | (k : ℕ∞) < T x} ≤ C * K * (θ * Real.exp (-h)) ^ k) :
    (∀ᵐ x ∂μ, T x ≠ ⊤) ∧ Summable (fun k : ℕ => μ.real {x | (k : ℕ∞) < T x}) := by
  have hr : θ * Real.exp (-h) < 1 := by
    have hh : 0 < h - Real.log θ := sub_pos.mpr ((Real.log_lt_iff_lt_exp hθ).mpr gap)
    simpa using tilted_ratio hθ hh
  have sg := summable_geometric_of_lt_one (mul_nonneg hθ.le (Real.exp_pos (-h)).le) hr
  have sm : Summable (fun k : ℕ => μ.real {x | (k : ℕ∞) < T x}) := by
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg)
      (fun i => tail (i + 1) (Nat.succ_pos _)) ((summable_nat_add_iff 1).mpr (sg.mul_left (C * K)))
  refine ⟨?_, sm⟩
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto sm.tendsto_atTop_zero
  apply Eventually.of_forall
  intro k
  refine measureReal_mono ?_ (measure_ne_top μ _)
  intro x hx
  have eq : T x = ⊤ := not_not.mp hx
  exact show (k : ℕ∞) < T x from eq.symm ▸ ENat.coe_lt_top k

/-- Exact positive level masses form a probability distribution. -/
theorem level_law
    (start : {x | (↑(0 : ℕ) : ℕ∞) < T x} = Set.univ)
    (meas : ∀ k : ℕ, MeasurableSet {x | (k : ℕ∞) < T x})
    (sm : Summable (fun k : ℕ => μ.real {x | (k : ℕ∞) < T x})) :
    (∀ n : ℕ, MeasurableSet {x | T x = ↑(n+1 : ℕ)}) ∧
    HasSum (fun n : ℕ => μ.real {x | T x = ↑(n+1 : ℕ)}) 1 := by
  let E := fun k : ℕ => {x | (k : ℕ∞) < T x}
  have eq (n : ℕ) : {x | T x = ↑(n+1 : ℕ)} = E n \ E (n+1) := by
    ext x
    change T x = ↑(n+1 : ℕ) ↔ (n : ℕ∞) < T x ∧ ¬ ↑(n+1 : ℕ) < T x
    generalize T x = t
    induction t using ENat.recTopCoe with
    | top => exact iff_of_false (ENat.coe_ne_top (n+1)).symm (fun p => p.2 (ENat.coe_lt_top _))
    | coe i =>
      rw [Nat.cast_inj, ENat.coe_lt_coe, ENat.coe_lt_coe]
      omega
  refine ⟨fun n => by rw [eq]; exact (meas n).diff (meas _), ?_⟩
  have mass (n : ℕ) : μ.real {x | T x = ↑(n+1 : ℕ)} = μ.real (E n) - μ.real (E (n+1)) := by
    rw [eq]
    exact measureReal_diff (fun _ hx => lt_trans (ENat.coe_lt_coe.mpr (Nat.lt_succ_self n)) hx)
      (meas (n+1))
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg) 1).mpr
  have e0 : μ.real (E 0) = 1 := by rw [show E 0 = Set.univ from start, measureReal_univ_eq_one]
  have partialSum (n : ℕ) :
      ∑ i ∈ Finset.range n, μ.real {x | T x = ↑(i+1 : ℕ)} = 1 - μ.real (E n) := by
    simp only [mass]
    rw [Finset.sum_range_sub' (fun i => μ.real (E i)), e0]
  simp only [partialSum]
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub sm.tendsto_atTop_zero

/-- Discrete expectation on the actual level sets, with no conversion of infinity. -/
theorem exp_moment (hθ : 0 < θ) {a : ℝ} (ha : a < h - Real.log θ)
    (tail : ∀ k : ℕ, 0 < k → μ.real {x | (k : ℕ∞) < T x} ≤ C * K * (θ * Real.exp (-h)) ^ k) :
    Summable (fun n : ℕ => Real.exp (a * ((n : ℝ) + 1)) * μ.real {x | T x = ↑(n+1 : ℕ)}) := by
  have sg := summable_geometric_of_lt_one
    (mul_nonneg (Real.exp_pos a).le (mul_nonneg hθ.le (Real.exp_pos (-h)).le)) (tilted_ratio hθ ha)
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le measureReal_nonneg) _
    ((summable_nat_add_iff 1).mpr (sg.mul_left (Real.exp a * (C * K))))
  intro i
  let n := i + 1
  have sub : {x | T x = ↑(n+1 : ℕ)} ⊆ {x | (n : ℕ∞) < T x} := by
    intro x hx
    change T x = ↑(n+1 : ℕ) at hx
    change (n : ℕ∞) < T x
    rw [hx]
    exact ENat.coe_lt_coe.mpr (Nat.lt_succ_self n)
  calc
    _ ≤ Real.exp (a * ((n : ℝ) + 1)) * (C * K * (θ * Real.exp (-h)) ^ n) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono sub).trans (tail n (Nat.succ_pos _)))
        (Real.exp_pos _).le
    _ = Real.exp a * (C * K) * (Real.exp a * (θ * Real.exp (-h))) ^ n := by
      rw [mul_add, mul_one, mul_comm a (n : ℝ), Real.exp_add, Real.exp_nat_mul, mul_pow]
      ring

omit [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- This implication can be applied at each point, or under an a.e. quantifier. -/
theorem cutoff
    (persist : ∀ x i j, 0 < i → i ≤ j → R i (block z m i x) → R j (block z m j x))
    (miss : ∀ k, 0 < k → ∀ w, adm k w → ¬R k w → w ∈ avoid k)
    {L : ℕ} (pos : 0 < L) (empty : avoid L = ∅)
    {x : Ω} (hx : adm L (block z m L x)) : wait z m R x ≤ (L : ℕ∞) := by
  apply (wait_le_iff persist x L).mpr
  refine ⟨pos, ?_⟩
  by_contra neg
  have mem := miss L pos _ hx neg
  rw [empty] at mem
  exact Finset.notMem_empty _ mem

/-- Source estimate at one cut. The word count and the cylinder estimate
are inputs. Neither shift dynamics nor independence is needed here. -/
theorem source_tail
    (obs : ∀ i, Measurable fun x => z x i)
    (persist : ∀ x i j, 0 < i → i ≤ j → R i (block z m i x) → R j (block z m j x))
    (support : ∀ k, 0 < k → ∀ᵐ x ∂μ, adm k (block z m k x))
    (miss : ∀ k, 0 < k → ∀ w, adm k w → ¬R k w → w ∈ avoid k)
    (hK : 0 ≤ K) (hθ : 0 < θ) (gap : θ < Real.exp h)
    (count : ∀ k, 0 < k → ((avoid k).card : ℝ) ≤ C * θ ^ k)
    (cut : ∀ k, 0 < k → ∀ w ∈ avoid k,
      μ.real {x | block z m k x = w} ≤ K * Real.exp (-(k : ℝ) * h)) :
    let S := wait z m R
    μ.real {x | (↑(0 : ℕ) : ℕ∞) < S x} = 1 ∧
    (∀ k : ℕ, 0 < k → μ.real {x | (k : ℕ∞) < S x} ≤ C * K * (θ * Real.exp (-h)) ^ k) ∧
    (∀ᵐ x ∂μ, S x ≠ ⊤) ∧ Summable (fun k : ℕ => μ.real {x | (k : ℕ∞) < S x}) ∧
    (∀ n : ℕ, MeasurableSet {x | S x = ↑(n+1 : ℕ)}) ∧
    HasSum (fun n : ℕ => μ.real {x | S x = ↑(n+1 : ℕ)}) 1 ∧
    (∀ a : ℝ, 0 < a → a < h - Real.log θ →
      Summable (fun n : ℕ => Real.exp (a * ((n : ℝ) + 1)) * μ.real {x | S x = ↑(n+1 : ℕ)})) ∧
    (∀ L, 0 < L → avoid L = ∅ → (∀ᵐ x ∂μ, S x ≤ (L : ℕ∞)) ∧
      ((∀ x, adm L (block z m L x)) → ∀ x, S x ≤ (L : ℕ∞))) := by
  obtain ⟨zero, measurable, cover⟩ := observed_cover obs persist support miss
  have tail (k : ℕ) (hk : 0 < k) :
      μ.real {x | (k : ℕ∞) < wait z m R x} ≤ C * K * (θ * Real.exp (-h)) ^ k :=
    cylinder_bound _ (fun w => {x | block z m k x = w}) (avoid k) hK
      (cover k hk) (count k hk) (cut k hk)
  obtain ⟨finite, sm⟩ := finite_and_summable hθ gap tail
  obtain ⟨levels, law⟩ := level_law zero measurable sm
  refine ⟨by rw [zero, measureReal_univ_eq_one], tail, finite, sm, levels, law,
    fun _ _ ha => exp_moment hθ ha tail, ?_⟩
  intro L pos empty
  exact ⟨(support L pos).mono fun _ hx => cutoff persist miss pos empty hx,
    fun all x => cutoff persist miss pos empty (all x)⟩

end P2A.SourceTail
