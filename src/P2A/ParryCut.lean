import P2A.SourceTail
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

open Finset MeasureTheory Filter
open P2A.Core P2A.SourceTail

/-! Stationary edge probabilities and spatial block entropy, with parallel edges named. -/
namespace P2A.ParryCut

universe u v w z

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] {G : Graph V E}
    {l r : V → ℝ} {L : ℝ}

noncomputable def transition (G : Graph V E) (r : V → ℝ) (L : ℝ) (e : E) : ℝ :=
  r (G.dst e) / (L * r (G.src e))

/-- The two eigen-equations are written as sums over named edges. -/
theorem stationary [DecidableEq V] (hp : 0 < L) (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i)
    (norm : ∑ i, l i * r i = 1)
    (right : ∀ i, (∑ e ∈ univ.filter (fun e => G.src e = i), r (G.dst e)) = L * r i)
    (left : ∀ j, (∑ e ∈ univ.filter (fun e => G.dst e = j), l (G.src e)) = L * l j) :
    (∀ i, 0 < l i * r i) ∧ (∑ i, l i * r i = 1) ∧
    (∀ e, 0 < transition G r L e) ∧
    (∀ i, (∑ e ∈ univ.filter (fun e => G.src e = i), transition G r L e) = 1) ∧
    (∀ j, (∑ e ∈ univ.filter (fun e => G.dst e = j),
      (l (G.src e) * r (G.src e)) * transition G r L e) = l j * r j) := by
  refine ⟨fun i => mul_pos (hl i) (hr i), norm,
    fun e => div_pos (hr _) (mul_pos hp (hr _)), ?_, ?_⟩
  · intro i
    calc
      _ = (∑ e ∈ univ.filter (fun e => G.src e = i), r (G.dst e)) / (L * r i) := by
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro e he
        rw [transition, (mem_filter.mp he).2, div_eq_mul_inv]
      _ = 1 := by rw [right, div_self (mul_pos hp (hr i)).ne']
  · intro j
    calc
      _ = (∑ e ∈ univ.filter (fun e => G.dst e = j), l (G.src e)) * (r j / L) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro e he
        rw [transition, (mem_filter.mp he).2]
        have h := (hr (G.src e)).ne'
        field_simp
      _ = l j * r j := by rw [left]; field_simp

/-- Conditional product along a composable walk. -/
noncomputable def steps (r : V → ℝ) (L : ℝ) :
    {i j : V} → {k : ℕ} → G.Walk i j k → ℝ
  | _, _, _, .nil _ => 1
  | _, _, _, .cons e p => transition G r L e * steps r L p

theorem telescope (hp : 0 < L) (hr : ∀ i, 0 < r i) (l : V → ℝ)
    {i j : V} {k : ℕ} (p : G.Walk i j k) :
    (l i * r i) * steps r L p = l i * r j / L ^ k := by
  have prod : steps r L p = r j / (L ^ k * r i) := by
    induction p with
    | nil x => simp [steps, (hr x).ne']
    | cons e q ih =>
      rw [steps, ih, transition, pow_succ]
      have h₁ := (hr (G.src e)).ne'
      have h₂ := (hr (G.dst e)).ne'
      field_simp
  rw [prod]
  have h := (hr i).ne'
  field_simp

variable {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : Type z} [Fintype A] {k : ℕ}

/-- Spatial labels, in walk order, with the first edge at index zero. -/
def spell (label : E → A) :
    {i j : V} → {n : ℕ} → G.Walk i j n → (Fin n → A)
  | _, _, _, .nil _ => Fin.elim0
  | _, _, _, .cons e p => Fin.cons (label e) (spell label p)

theorem extrema [Nonempty V] (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i) :
    ∃ a b c d : V, 0 < l a * r b ∧ 0 < l c * r d ∧
      ∀ i j, l a * r b ≤ l i * r j ∧ l i * r j ≤ l c * r d := by
  obtain ⟨a, _, ha⟩ := exists_min_image univ l univ_nonempty
  obtain ⟨b, _, hb⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨c, _, hc⟩ := exists_max_image univ l univ_nonempty
  obtain ⟨d, _, hd⟩ := exists_max_image univ r univ_nonempty
  exact ⟨a, b, c, d, mul_pos (hl _) (hr _), mul_pos (hl _) (hr _), fun i j =>
    ⟨mul_le_mul (ha i (mem_univ i)) (hb j (mem_univ j)) (hr _).le (hl _).le,
      mul_le_mul (hc i (mem_univ i)) (hd j (mem_univ j)) (hr _).le (hl _).le⟩⟩

/-- A union of disjoint named outcomes with measurable singleton fibers. -/
theorem partition_mass {P : Type*} (X : Ω → P)
    (meas : ∀ p, MeasurableSet {x | X x = p}) (s : Finset P) :
    MeasurableSet {x | X x ∈ s} ∧
    μ.real {x | X x ∈ s} = ∑ p ∈ s, μ.real {x | X x = p} := by
  have eq : {x | X x ∈ s} = ⋃ p ∈ s, {x | X x = p} := by
    ext x
    simp
  rw [eq]
  refine ⟨MeasurableSet.biUnion s.countable_toSet (fun p _ => meas p), ?_⟩
  refine measureReal_biUnion_finset ?_ ?_ (fun _ _ => measure_ne_top μ _)
  · intro p _ q _ h
    exact Set.disjoint_left.mpr fun _ hp hq => h (Eq.trans (Eq.symm hp) hq)
  · exact fun p _ => meas p

/-- The finite-dimensional premise is on individual named walks. Projection
sums their disjoint fibers, including an empty fiber for an impossible word. -/
theorem projected {B : ℕ} {lo hi : ℝ} (hp : 0 < L) (hlo : 0 < lo) (hhi : 0 < hi)
    (bounds : ∀ i j, lo ≤ l i * r j ∧ l i * r j ≤ hi) (hr : ∀ i, 0 < r i)
    (label : E → A) (obs : Ω → Core.Word A ⟨k⟩)
    (X : Ω → Σ i : V, Σ j : V, G.Walk i j k)
    (meas : ∀ p, MeasurableSet {x | X x = p})
    (law : ∀ p, μ.real {x | X x = p} =
      (l p.1 * r p.1) * steps r L p.2.2)
    (project : ∀ x, obs x = spell label (X x).2.2)
    (fib : Core.Word A ⟨k⟩ → Finset (Σ i : V, Σ j : V, G.Walk i j k))
    (exactFib : ∀ w p, p ∈ fib w ↔ spell label p.2.2 = w)
    (mult : ∀ w, (fib w).card ≤ B) :
    let q := fun w : Core.Word A ⟨k⟩ => μ.real {x | obs x = w}
    (∑ w, q w) = 1 ∧ ∀ w, 0 ≤ q w ∧ q w ≤ (B : ℝ) * hi / L ^ k ∧
      (0 < q w → lo / L ^ k ≤ q w) := by
  have events (w : Core.Word A ⟨k⟩) : {x | obs x = w} = {x | X x ∈ fib w} := by
    ext x
    simp only [Set.mem_setOf_eq, exactFib, project]
  have mw (w : Core.Word A ⟨k⟩) : MeasurableSet {x | obs x = w} := by
    rw [events]
    exact (partition_mass (μ := μ) X meas (fib w)).1
  refine ⟨?_, ?_⟩
  · simpa using (partition_mass (μ := μ) obs mw univ).2.symm
  · intro w
    have eq : μ.real {x | obs x = w} = ∑ p ∈ fib w, l p.1 * r p.2.1 / L ^ k := by
      rw [events, (partition_mass (μ := μ) X meas (fib w)).2]
      apply sum_congr rfl
      intro p _
      rw [law, telescope hp hr]
    dsimp only
    refine ⟨measureReal_nonneg, ?_, ?_⟩
    · rw [eq]
      calc
        _ ≤ ∑ _p ∈ fib w, hi / L ^ k :=
          sum_le_sum fun p _ => div_le_div_of_nonneg_right (bounds p.1 p.2.1).2 (pow_pos hp k).le
        _ = ((fib w).card : ℝ) * (hi / L ^ k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * (hi / L ^ k) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (mult w)) (div_pos hhi (pow_pos hp k)).le
        _ = _ := (mul_div_assoc _ _ _).symm
    · rw [eq]
      intro pos
      have ne : (fib w).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at pos
        exact lt_irrefl _ pos
      obtain ⟨p, mem⟩ := ne
      have lower (t : Σ i : V, Σ j : V, G.Walk i j k) :
          lo / L ^ k ≤ l t.1 * r t.2.1 / L ^ k :=
        div_le_div_of_nonneg_right (bounds t.1 t.2.1).1 (pow_pos hp k).le
      exact (lower p).trans (single_le_sum
        (f := fun t : Σ i : V, Σ j : V, G.Walk i j k => l t.1 * r t.2.1 / L ^ k)
        (fun t _ => (div_pos hlo (pow_pos hp k)).le.trans (lower t)) mem)

variable {W : Type*} [Fintype W]

/-- Shannon entropy in nats. A zero probability contributes zero. -/
noncomputable def entropy (q : W → ℝ) : ℝ := ∑ w, q w * (-Real.log (q w))

theorem entropy_lower (q : W → ℝ) {K : ℝ} (hp : 0 < L) (hk : 0 < K)
    (norm : ∑ w, q w = 1) (nn : ∀ w, 0 ≤ q w) (upper : ∀ w, q w ≤ K / L ^ k) :
    (k : ℝ) * Real.log L - Real.log K ≤ entropy q := by
  calc
    _ = (∑ w, q w) * ((k : ℝ) * Real.log L - Real.log K) := by rw [norm, one_mul]
    _ ≤ entropy q := by
      rw [sum_mul, entropy]
      apply sum_le_sum
      intro w _
      rcases (nn w).eq_or_lt with zero | pos
      · simp [← zero]
      · have h := Real.log_le_log pos (upper w)
        rw [Real.log_div hk.ne' (pow_pos hp k).ne', Real.log_pow] at h
        exact mul_le_mul_of_nonneg_left (by linarith) pos.le

/-- A positive word mass includes at least one path. -/
theorem support_count (q : W → ℝ) {c : ℝ} (hp : 0 < L) (hc : 0 < c)
    (norm : ∑ w, q w = 1) (nn : ∀ w, 0 ≤ q w)
    (lower : ∀ w, 0 < q w → c / L ^ k ≤ q w) :
    ((univ.filter fun w => 0 < q w).card : ℝ) ≤ L ^ k / c := by
  let s := univ.filter fun w => 0 < q w
  have bound : (s.card : ℝ) * (c / L ^ k) ≤ 1 := by
    calc
      _ = ∑ _w ∈ s, c / L ^ k := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ s, q w := sum_le_sum fun w hw => lower w (mem_filter.mp hw).2
      _ ≤ ∑ w, q w := sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun w _ _ => nn w)
      _ = 1 := norm
  rw [← mul_div_assoc, div_le_iff₀ (pow_pos hp k), one_mul] at bound
  exact (le_div_iff₀ hc).mpr bound

/-- Compare with a uniform reference weight 1/D on the positive support.
D is allowed to be a real upper bound for the support size. -/
theorem entropy_upper (q : W → ℝ) {D : ℝ} (hd : 0 < D)
    (norm : ∑ w, q w = 1) (nn : ∀ w, 0 ≤ q w)
    (count : ((univ.filter fun w => 0 < q w).card : ℝ) ≤ D) :
    entropy q ≤ Real.log D := by
  let s := univ.filter fun w => 0 < q w
  have total : ∑ w ∈ s, q w = 1 := by
    refine Eq.trans (sum_filter_of_ne ?_) norm
    intro w _ ne
    exact lt_of_le_of_ne (nn w) (Ne.symm ne)
  have restrict : entropy q = ∑ w ∈ s, q w * (-Real.log (q w)) := by
    symm
    apply sum_filter_of_ne
    intro w _ ne
    exact lt_of_le_of_ne (nn w) fun h => ne (by rw [← h, zero_mul])
  have term (w : W) (hw : w ∈ s) :
      q w * (-Real.log (q w)) ≤ q w * Real.log D + (D⁻¹ - q w) := by
    have pos : 0 < q w := (mem_filter.mp hw).2
    have t := Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hd) pos)
    rw [Real.log_div (inv_pos.mpr hd).ne' pos.ne', Real.log_inv] at t
    have u := mul_le_mul_of_nonneg_left t pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ pos.ne', mul_one] at u
    linarith
  rw [restrict]
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, total, sum_const, nsmul_eq_mul, one_mul]
  have small : (s.card : ℝ) * D⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hd, one_mul]
    exact count
  linarith

/-- A sequence of finite distributions with both path bounds has this rate. -/
theorem entropy_rate {F : ℕ → Type*} [∀ n, Fintype (F n)] (q : ∀ n, F n → ℝ)
    {c K : ℝ} (hp : 0 < L) (hc : 0 < c) (hk : 0 < K)
    (bounds : ∀ n : ℕ, 0 < n → (∑ w, q n w) = 1 ∧
      ∀ w, 0 ≤ q n w ∧ q n w ≤ K / L ^ n ∧ (0 < q n w → c / L ^ n ≤ q n w)) :
    Tendsto (fun n => entropy (q n) / (n : ℝ)) atTop (nhds (Real.log L)) := by
  have lim (b : ℝ) :
      Tendsto (fun n : ℕ => Real.log L - b / (n : ℝ)) atTop (nhds (Real.log L)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Real.log L)).sub
      ((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop)
  have eq (n : ℕ) (hn : 0 < n) (b : ℝ) :
      Real.log L - b / (n : ℝ) = ((n : ℝ) * Real.log L - b) / n := by
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (Real.log K)) (lim (Real.log c)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨norm, h⟩ := bounds n hn
    rw [eq n hn]
    exact div_le_div_of_nonneg_right
      (entropy_lower (q n) hp hk norm (fun w => (h w).1) (fun w => (h w).2.1)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨norm, h⟩ := bounds n hn
    have count := support_count (q n) hp hc norm (fun w => (h w).1) (k := n) (fun w => (h w).2.2)
    have upper := entropy_upper (q n) (div_pos (pow_pos hp n) hc) norm (fun w => (h w).1) count
    rw [Real.log_div (pow_pos hp n).ne' hc.ne', Real.log_pow] at upper
    rw [eq n hn]
    exact div_le_div_of_nonneg_right upper (Nat.cast_nonneg _)

/-- Exact finite-dimensional hypothesis at every spatial cut. Each walk
includes its initial vertex and its named edges. -/
def NamedLaw (G : Graph V E) (label : E → A) (l r : V → ℝ) (L : ℝ) (B : ℕ)
    (μ : Measure Ω) (y : Ω → Line A) : Prop :=
  ∀ (m : ℤ) (n : ℕ), 0 < n →
    ∃ X : Ω → (Σ i : V, Σ j : V, G.Walk i j n),
    ∃ fib : Core.Word A ⟨n⟩ → Finset (Σ i : V, Σ j : V, G.Walk i j n),
      (∀ p, MeasurableSet {x | X x = p}) ∧
      (∀ p, μ.real {x | X x = p} = (l p.1 * r p.1) * steps r L p.2.2) ∧
      (∀ x, block y m n x = spell label (X x).2.2) ∧
      (∀ w p, p ∈ fib w ↔ spell label p.2.2 = w) ∧
      (∀ w, (fib w).card ≤ B)

theorem one_edge (hp : 0 < L) (hr : ∀ i, 0 < r i) (l : V → ℝ)
    (label : E → A) (e : E) :
    (l (G.src e) * r (G.src e)) * transition G r L e =
      l (G.src e) * r (G.dst e) / L ∧
    spell label (G := G) (.cons e (.nil (G.dst e))) 0 = label e := by
  constructor
  · simpa only [steps, mul_one, Nat.zero_add, pow_one] using
      telescope hp hr l (G := G) (.cons e (.nil (G.dst e)))
  · rfl

/-- One constant for all cuts, and a block-entropy rate at each cut.
Only the named path marginals are needed once the law is specified. -/
theorem source_law [Nonempty V] {label : E → A} {y : Ω → Line A} {B : ℕ}
    (hp : 0 < L) (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i) (hb : 0 < B)
    (law : NamedLaw G label l r L B μ y) :
    ∃ a b : V, 0 < (B : ℝ) * (l a * r b) ∧
      (∀ (m : ℤ) (n : ℕ), 0 < n → ∀ w,
        μ.real {x | block y m n x = w} ≤
          (B : ℝ) * (l a * r b) * Real.exp (-(n : ℝ) * Real.log L)) ∧
      ∀ m : ℤ, Tendsto (fun n : ℕ =>
        entropy (fun w : Core.Word A ⟨n⟩ => μ.real {x | block y m n x = w}) / (n : ℝ))
        atTop (nhds (Real.log L)) := by
  obtain ⟨i, j, a, b, low, high, bounds⟩ := extrema hl hr
  let q := fun (m : ℤ) (n : ℕ) (w : Core.Word A ⟨n⟩) => μ.real {x | block y m n x = w}
  have hK := mul_pos (show (0 : ℝ) < B from Nat.cast_pos.mpr hb) high
  have data (m : ℤ) (n : ℕ) (hn : 0 < n) :
      (∑ w, q m n w) = 1 ∧ ∀ w, 0 ≤ q m n w ∧
        q m n w ≤ (B : ℝ) * (l a * r b) / L ^ n ∧
        (0 < q m n w → l i * r j / L ^ n ≤ q m n w) := by
    obtain ⟨X, fib, meas, path, proj, exactFib, mult⟩ := law m n hn
    exact projected hp low high bounds hr label (block y m n) X meas path proj fib exactFib mult
  refine ⟨a, b, hK, ?_, fun m => entropy_rate (q m) hp low hK (data m)⟩
  intro m n hn w
  rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp, ← div_eq_mul_inv]
  exact ((data m n hn).2 w).2.1

end P2A.ParryCut
