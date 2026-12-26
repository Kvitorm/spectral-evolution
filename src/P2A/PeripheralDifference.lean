import P2A.TraceGrowth

/-! Signed power sums on the full sequence of natural widths. -/
namespace P2A.PeripheralDifference
open Filter
open scoped Topology Classical

/-- Repeated occurrences contribute signed multiplicities, including cancellations. -/
theorem unit_iff (A B : Multiset ℂ) (T : ℕ)
    (ha : ∀ z ∈ A, ‖z‖ ≤ 1) (hb : ∀ z ∈ B, ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ => (A.map fun z => z ^ n).sum -
      (T : ℂ) * (B.map fun z => z ^ n).sum) atTop (𝓝 0) ↔
      ∀ z : ℂ, ‖z‖ = 1 → A.count z = T * B.count z := by
  let S := A.toFinset ∪ B.toFinset
  let c := fun z => (A.count z : ℂ) - (T : ℂ) * (B.count z : ℂ)
  have coeff (z : ℂ) : c z = 0 ↔ A.count z = T * B.count z := by
    simp only [c, sub_eq_zero, ← Nat.cast_mul, Nat.cast_inj]
  have group (D : Multiset ℂ) (sub : D.toFinset ⊆ S) (n : ℕ) :
      (D.map fun z => z ^ n).sum = ∑ z ∈ S, (D.count z : ℂ) * z ^ n := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    apply Finset.sum_subset sub
    intro z _ hz
    simp [Multiset.count_eq_zero.mpr (fun h => hz (Multiset.mem_toFinset.mpr h))]
  have eqn (n : ℕ) : (A.map fun z => z ^ n).sum -
      (T : ℂ) * (B.map fun z => z ^ n).sum = ∑ z ∈ S, c z * z ^ n := by
    rw [group A Finset.subset_union_left, group B Finset.subset_union_right,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [c, sub_mul, mul_assoc]
  let P := S.filter (fun z => ‖z‖ = 1)
  let I := S.filter (fun z => ¬ ‖z‖ = 1)
  have inner : Tendsto (fun n : ℕ => ∑ z ∈ I, c z * z ^ n) atTop (𝓝 0) := by
    have hi : ∀ z ∈ I, Tendsto (fun n : ℕ => c z * z ^ n) atTop (𝓝 0) := by
      intro z hz
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hz
      have le : ‖z‖ ≤ 1 := by
        rcases Finset.mem_union.mp hs with h | h
        · exact ha z (Multiset.mem_toFinset.mp h)
        · exact hb z (Multiset.mem_toFinset.mp h)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (lt_of_le_of_ne le hn)).const_mul (c z)
    simpa using tendsto_finset_sum I hi
  have splitSum (n : ℕ) : (∑ z ∈ P, c z * z ^ n) + (∑ z ∈ I, c z * z ^ n) =
      ∑ z ∈ S, c z * z ^ n :=
    Finset.sum_filter_add_sum_filter_not S (fun z => ‖z‖ = 1) _
  constructor
  · intro h z hz
    by_cases hs : z ∈ S
    · have hp : Tendsto (fun n : ℕ => ∑ w ∈ P, c w * w ^ n) atTop (𝓝 0) := by
        have hd := h.sub inner
        rw [sub_zero] at hd
        refine hd.congr' (Eventually.of_forall fun n => ?_)
        rw [eqn, ← splitSum, add_sub_cancel_right]
      exact (coeff z).mp (MatrixProbe.separate P c
        (fun _ hw => (Finset.mem_filter.mp hw).2) hp z (Finset.mem_filter.mpr ⟨hs, hz⟩))
    · simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at hs
      rw [Multiset.count_eq_zero.mpr hs.1, Multiset.count_eq_zero.mpr hs.2, mul_zero]
  · intro h
    refine inner.congr' (Eventually.of_forall fun n => ?_)
    have zero : (∑ z ∈ P, c z * z ^ n) = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      rw [(coeff z).mpr (h z (Finset.mem_filter.mp hz).2), zero_mul]
    dsimp only
    rw [eqn, ← splitSum, zero, zero_add]

/-- A common positive scale preserves the counts at the corresponding phases. -/
theorem radius_iff (A B : Multiset ℂ) (T : ℕ) (R : ℝ) (hr : 0 < R)
    (ha : ∀ z ∈ A, ‖z‖ ≤ R) (hb : ∀ z ∈ B, ‖z‖ ≤ R) :
    Tendsto (fun n : ℕ => ((A.map fun z => z ^ n).sum -
      (T : ℂ) * (B.map fun z => z ^ n).sum) / (R : ℂ) ^ n) atTop (𝓝 0) ↔
      ∀ z : ℂ, ‖z‖ = R → A.count z = T * B.count z := by
  let f := fun z : ℂ => z / (R : ℂ)
  have nr : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have inj : Function.Injective f := fun _ _ h => (div_left_inj' ne).mp h
  have cnt (D : Multiset ℂ) (z : ℂ) : (D.map f).count (f z) = D.count z := by
    induction D using Multiset.induction_on with
    | empty => simp
    | cons x D ih => simp [Multiset.count_cons, inj.eq_iff, ih]
  have bound (D : Multiset ℂ) (hd : ∀ z ∈ D, ‖z‖ ≤ R) :
      ∀ z ∈ D.map f, ‖z‖ ≤ 1 := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    dsimp only [f]
    rw [norm_div, nr, div_le_one hr]
    exact hd x hx
  have normed (D : Multiset ℂ) (n : ℕ) :
      ((D.map f).map fun z => z ^ n).sum = (D.map fun z => z ^ n).sum / (R : ℂ) ^ n := by
    rw [Multiset.map_map]
    simp only [Function.comp_def, f, div_pow]
    simp only [div_eq_mul_inv, Multiset.sum_map_mul_right]
  have key := unit_iff (A.map f) (B.map f) T (bound A ha) (bound B hb)
  simp only [normed, ← mul_div_assoc, ← sub_div] at key
  rw [key]
  constructor
  · intro h z hz
    have hh := h (f z) (by dsimp only [f]; rw [norm_div, nr, hz, div_self hr.ne'])
    rwa [cnt, cnt] at hh
  · intro h z hz
    have hf : f (z * (R : ℂ)) = z := mul_div_cancel_right₀ z ne
    rw [← hf, cnt, cnt]
    exact h _ (by rw [norm_mul, hz, nr, one_mul])

end P2A.PeripheralDifference
