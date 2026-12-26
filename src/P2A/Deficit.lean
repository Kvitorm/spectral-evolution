import P2A.Core
import P2A.Scalar
import Mathlib.Analysis.Asymptotics.Defs

namespace P2A.Deficit

open P2A.Core P2A.Scalar Finset Asymptotics Filter

universe u v

section FiniteMap

variable {X : Type u} [Fintype X] [DecidableEq X] (g : X → X)

/-- The image after j iterations, including the full space at time zero. -/
def imageAt (j : ℕ) : Finset X := univ.image (g^[j])

/-- The missing count in real arithmetic. -/
noncomputable def G (j : ℕ) : ℝ := Fib.deficit g ⟨j⟩

theorem image_succ_subset (j : ℕ) : imageAt g (j + 1) ⊆ imageAt g j := by
  intro y hy
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨g x, mem_univ _, Function.iterate_succ_apply g j x |>.symm⟩

private theorem image_succ (j : ℕ) : imageAt g (j + 1) = (imageAt g j).image g := by
  unfold imageAt
  rw [image_image, Function.iterate_succ' g j]

/-- A predecessor of a disappearing value must itself have disappeared.
The reverse inclusion may fail because several points can have the same image. -/
theorem lost_subset_image (j : ℕ) :
    imageAt g (j + 1) \ imageAt g (j + 2) ⊆
      (imageAt g j \ imageAt g (j + 1)).image g := by
  intro y hy
  obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
  rw [image_succ g j] at hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hx, ?_⟩, rfl⟩
  intro h
  apply hn
  rw [image_succ g (j + 1)]
  exact mem_image.mpr ⟨x, h, rfl⟩

theorem deficit_add_image (j : ℕ) :
    G g j + (imageAt g j).card = (Fintype.card X : ℝ) := by
  have he : (univ.filter fun y => Fib.size g ⟨j⟩ y = 0) = univ \ imageAt g j := by
    ext y
    simp [Fib.size, card_eq_zero, filter_eq_empty_iff, imageAt]
  unfold G Fib.deficit Fib.bin
  rw [he, ← Nat.cast_add, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

theorem deficit_zero : G g 0 = 0 := by
  have h := deficit_add_image g 0
  simpa [imageAt] using h

theorem loss_eq_card (j : ℕ) :
    G g (j + 1) - G g j = ((imageAt g j \ imageAt g (j + 1)).card : ℝ) := by
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_eq_card (image_succ_subset g j))
  rw [Nat.cast_add] at h
  linarith [deficit_add_image g j, deficit_add_image g (j + 1)]

theorem loss_decreases (j : ℕ) :
    G g (j + 2) - G g (j + 1) ≤ G g (j + 1) - G g j := by
  rw [loss_eq_card g (j + 1), loss_eq_card g j]
  exact Nat.cast_le.mpr ((card_le_card (lost_subset_image g j)).trans card_image_le)

/-- Negative loss at step i. Only positive indices enter the sums. -/
noncomputable def negLoss (i : ℕ) : ℝ := G g i.pred - G g i

private theorem negLoss_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    negLoss g i ≤ negLoss g j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    apply ih.trans
    cases j with
    | zero => omega
    | succ m =>
      simp only [negLoss, Nat.pred_succ]
      linarith [loss_decreases g m]

private theorem sum_negLoss (j : ℕ) : partialSum (negLoss g) j = -G g j := by
  induction j with
  | zero => simp [partialSum, deficit_zero]
  | succ j ih =>
    unfold partialSum at *
    rw [sum_Icc_succ_top (by omega : 1 ≤ j + 1), ih]
    simp only [negLoss, Nat.pred_succ]
    ring

/-- The sample controls the full spread of the successive losses. -/
theorem sampled_spread {p k T : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    negLoss g T - negLoss g 1 ≤ (k : ℝ) * G g p - G g T := by
  have hm : MonotoneOn (negLoss g) (Set.Icc 1 T) :=
    fun _ hi _ _ hij => negLoss_mono g hi.1 hij
  have h := powerLowerBound (negLoss g) hp hk hT hm
  rw [sum_negLoss, sum_negLoss] at h
  linarith

theorem sampled_nonneg {p k T : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    0 ≤ (k : ℝ) * G g p - G g T := by
  have hpT : p ≤ T := hT ▸ Nat.le_mul_of_pos_right p (by omega : 0 < k)
  exact (sub_nonneg.mpr (negLoss_mono g le_rfl (hp.trans hpT))).trans
    (sampled_spread g hp hk hT)

/-- The first error is zero. Each subsequent step adds at most the sampled deficit. -/
theorem powerG {p k T r : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (hr : 1 ≤ r) (hrT : r ≤ T) :
    0 ≤ (r : ℝ) * G g 1 - G g r ∧
    (r : ℝ) * G g 1 - G g r ≤ ((r : ℝ) - 1) * ((k : ℝ) * G g p - G g T) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    obtain ⟨hl, hu⟩ := ih (by omega)
    have hstep : 0 ≤ negLoss g (j + 1) - negLoss g 1 :=
      sub_nonneg.mpr (negLoss_mono g le_rfl (by omega))
    have hbound : negLoss g (j + 1) - negLoss g 1 ≤ (k : ℝ) * G g p - G g T :=
      (sub_le_sub (negLoss_mono g (by omega) hrT) (le_refl (negLoss g 1))).trans (sampled_spread g hp hk hT)
    have he : ((↑(j + 1) : ℝ) * G g 1 - G g (j + 1)) =
        ((j : ℝ) * G g 1 - G g j) + (negLoss g (j + 1) - negLoss g 1) := by
      simp only [negLoss, Nat.pred_succ, deficit_zero, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    refine ⟨add_nonneg hl hstep, (add_le_add hu hbound).trans ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

end FiniteMap

section Families

variable {ι : Type v} {X : ι → Type u} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (g : ∀ i, X i → X i) {l : Filter ι} {scale : ι → ℝ}

/-- A single sampled little-oh estimate controls every fixed fine time in the horizon.
The index type, filter, finite spaces and endomaps may all be chosen by the caller. -/
theorem powerG_isLittleO {p k T : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (_hscale : ∀ᶠ i in l, 0 < scale i)
    (hs : (fun i => (k : ℝ) * G (g i) p - G (g i) T) =o[l] scale) :
    ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (fun i => (r : ℝ) * G (g i) 1 - G (g i) r) =o[l] scale := by
  intro r hr hrT
  refine IsBigO.trans_isLittleO (isBigO_of_le' (c := (r : ℝ) - 1) l ?_) hs
  intro i
  obtain ⟨hl, hu⟩ := powerG (g i) hp hk hT hr hrT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hl,
    abs_of_nonneg (sampled_nonneg (g i) hp hk hT)]
  exact hu

/-- The same transfer in the signed-error convention. -/
theorem powerG_signed_isLittleO {p k T : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
    (hscale : ∀ᶠ i in l, 0 < scale i)
    (hs : (fun i => G (g i) T - (k : ℝ) * G (g i) p) =o[l] scale) :
    ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (fun i => G (g i) r - (r : ℝ) * G (g i) 1) =o[l] scale := by
  intro r hr hrT
  have h : (fun i => (k : ℝ) * G (g i) p - G (g i) T) =o[l] scale := by
    simpa only [Pi.neg_def, neg_sub] using hs.neg_left
  simpa only [Pi.neg_def, neg_sub] using
    (powerG_isLittleO g hp hk hT hscale h r hr hrT).neg_left

end Families

end P2A.Deficit
