import P2A.Walks
import P2A.Positive

/-! Full root limits for walk totals and nonreset words. -/

open Filter P2A.Core
open scoped Topology NNReal Matrix.Norms.Operator
namespace P2A.NonresetGrowth

/-- A fixed positive real factor contributes a limiting root of one. -/
theorem constant_root (c : ℝ) (hc : 0 < c) :
    Tendsto (fun k : ℕ => c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  simpa only [Real.rpow_zero] using
    h.rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hc.ne')

/-- Transfer a root limit across fixed two-sided multiplicative bounds.
Only a constant root appears in the denominator, so zeros of either
sequence and a zero limit cause no difficulty. -/
theorem root_transfer (x y : ℕ → ℝ) (C D : ℝ) (hC : 0 < C) (hD : 0 < D)
    (hx : ∀ k, 0 ≤ x k) (hy : ∀ k, 0 ≤ y k)
    (upper : ∀ k, y k ≤ C * x k) (lower : ∀ k, x k ≤ D * y k)
    {r : ℝ} (h : Tendsto (fun k : ℕ => x k ^ (1 / (k : ℝ))) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => y k ^ (1 / (k : ℝ))) atTop (𝓝 r) := by
  have lo := h.div (constant_root D hD) one_ne_zero
  have hi := (constant_root C hC).mul h
  rw [div_one] at lo
  rw [one_mul] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro k
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hD _)).mpr
    rw [mul_comm, ← Real.mul_rpow hD.le (hy k)]
    exact Real.rpow_le_rpow (hx k) (lower k) (by positivity)
  · intro k
    dsimp only
    rw [← Real.mul_rpow hC.le (hx k)]
    exact Real.rpow_le_rpow (hy k) (upper k) (by positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "C[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A
local notation "r[" A "]" => ENNReal.toReal (spectralRadius ℂ C[A])

/-- Maximum row sum of the kth power in the exact norm convention of countGrowth. -/
noncomputable def maxRow (A : Matrix ι ι ℕ) (k : ℕ) : ℝ :=
  ↑(Finset.univ.sup fun i => ∑ j, ((A ^ k) i j : ℝ≥0))

theorem maxRow_root (A : Matrix ι ι ℕ) :
    Tendsto (fun k : ℕ => maxRow A k ^ (1 / (k : ℝ))) atTop (𝓝 r[A]) := by
  have h := (ENNReal.tendsto_toReal (Positive.radius_ne_top A)).comp
    (MatrixProbe.countGrowth A)
  refine h.congr' (Eventually.of_forall fun k => ?_)
  exact ENNReal.toReal_ofReal (Real.rpow_nonneg (show 0 ≤ maxRow A k from
    NNReal.coe_nonneg _) _)

/-- Maximal row sum versus total walk count. Both vanish on an empty index type. -/
theorem row_bounds (A : Matrix ι ι ℕ) (k : ℕ) :
    maxRow A k ≤ ((∑ i, ∑ j, (A ^ k) i j : ℕ) : ℝ) ∧
    ((∑ i, ∑ j, (A ^ k) i j : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) * maxRow A k := by
  let f := fun i => ∑ j, ((A ^ k) i j : ℝ≥0)
  have l : Finset.univ.sup f ≤ ∑ i, f i :=
    Finset.sup_le fun i hi => Finset.single_le_sum (fun j _ => zero_le (f j)) hi
  have u : (∑ i, f i) ≤ ∑ _i : ι, Finset.univ.sup f :=
    Finset.sum_le_sum fun i hi => Finset.le_sup (f := f) hi
  constructor
  · simpa only [maxRow, f, Nat.cast_sum, NNReal.coe_sum, NNReal.coe_natCast] using
      NNReal.coe_le_coe.mpr l
  · simpa only [maxRow, f, Nat.cast_sum, NNReal.coe_sum, NNReal.coe_natCast,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using NNReal.coe_le_coe.mpr u

/-- All natural lengths, for every finite natural adjacency. -/
theorem total_root (A : Matrix ι ι ℕ) :
    Tendsto (fun k : ℕ => ((∑ i, ∑ j, (A ^ k) i j : ℕ) : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 r[A]) := by
  have hx : ∀ k, 0 ≤ maxRow A k := fun _ => NNReal.coe_nonneg _
  refine root_transfer (maxRow A) (fun k => ((∑ i, ∑ j, (A ^ k) i j : ℕ) : ℝ))
    ((Fintype.card ι : ℝ) + 1) 1 (by positivity) one_pos hx (fun _ => Nat.cast_nonneg _)
    ?_ ?_ (maxRow_root A)
  · intro k
    exact (row_bounds A k).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hx k))
  · intro k
    rw [one_mul]
    exact (row_bounds A k).1

theorem empty_total [IsEmpty ι] (A : Matrix ι ι ℕ) :
    (∀ k : ℕ, (∑ i, ∑ j, (A ^ k) i j) = 0) ∧ spectralRadius ℂ C[A] = 0 ∧
    Tendsto (fun k : ℕ => ((∑ i, ∑ j, (A ^ k) i j : ℕ) : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 0) := by
  refine ⟨fun _ => by simp, Positive.empty_radius A, ?_⟩
  simpa only [Positive.empty_radius, ENNReal.toReal_zero] using total_root A

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Every nonreset word has two orientations of a surviving pair, and
at most m(m-1) initial ordered pairs survive. No positivity assumption on
the word count or the radius is needed. -/
theorem nonreset_root (m : Machine S A) :
    Tendsto (fun k : ℕ => (m.nonresetCount ⟨k⟩ : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 r[m.pairGraph.adj]) := by
  let d := Fintype.card S * (Fintype.card S - 1)
  refine root_transfer
    (fun k => ((∑ i, ∑ j, (m.pairGraph.adj ^ k) i j : ℕ) : ℝ))
    (fun k => (m.nonresetCount ⟨k⟩ : ℝ)) 1 ((d : ℝ) + 1)
    one_pos (by positivity) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    ?_ ?_ (total_root m.pairGraph.adj)
  · intro k
    rw [one_mul]
    have h := (Walks.path_bounds m ⟨k⟩).1
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h)
  · intro k
    have h : (∑ i, ∑ j, (m.pairGraph.adj ^ k) i j) ≤ d * m.nonresetCount ⟨k⟩ :=
      (Walks.path_bounds m ⟨k⟩).2
    apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)

/-- Package finiteness with the all-length real limit. -/
theorem nonreset_growth (m : Machine S A) :
    spectralRadius ℂ C[m.pairGraph.adj] ≠ ⊤ ∧
    Tendsto (fun k : ℕ => (m.nonresetCount ⟨k⟩ : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 r[m.pairGraph.adj]) :=
  ⟨Positive.radius_ne_top _, nonreset_root m⟩

theorem singleton [Subsingleton S] (m : Machine S A) :
    (∀ k, m.nonresetCount k = 0) ∧ spectralRadius ℂ C[m.pairGraph.adj] = 0 ∧
    Tendsto (fun k : ℕ => (m.nonresetCount ⟨k⟩ : ℝ) ^ (1 / (k : ℝ)))
      atTop (𝓝 0) := by
  letI : IsEmpty (Pair S) := ⟨fun p => p.property (Subsingleton.elim _ _)⟩
  have hz := Positive.empty_radius m.pairGraph.adj
  refine ⟨?_, hz, ?_⟩
  · intro k
    have h := (Walks.path_bounds m k).1
    rw [(empty_total m.pairGraph.adj).1 k.val] at h
    omega
  · simpa only [hz, ENNReal.toReal_zero] using nonreset_root m

/-- A natural count with root limit zero must eventually vanish.
For a positive count, even the root is at least one. -/
theorem eventually_zero_of_root_zero (a : ℕ → ℕ)
    (h : Tendsto (fun k : ℕ => (a k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, a k = 0 := by
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with k hk
  by_contra ne
  have ha : (1 : ℝ) ≤ (a k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
  have hle := Real.rpow_le_rpow zero_le_one ha (show 0 ≤ 1 / (k : ℝ) by positivity)
  rw [Real.one_rpow] at hle
  exact hk.not_ge hle

theorem zero_radius_total (M : Matrix ι ι ℕ) (h : r[M] = 0) :
    ∀ᶠ k : ℕ in atTop, (∑ i, ∑ j, (M ^ k) i j) = 0 := by
  apply eventually_zero_of_root_zero (fun k => ∑ i, ∑ j, (M ^ k) i j)
  simpa only [h] using total_root M

theorem zero_radius_nonreset (m : Machine S A) (h : r[m.pairGraph.adj] = 0) :
    ∀ᶠ k : ℕ in atTop, m.nonresetCount ⟨k⟩ = 0 := by
  apply eventually_zero_of_root_zero (fun k => m.nonresetCount ⟨k⟩)
  simpa only [h] using nonreset_root m

end P2A.NonresetGrowth
