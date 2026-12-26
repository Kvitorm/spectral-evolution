import P2A.Deficit
import P2A.DefectLocal

/-! Signed defect and propagation of nonunit fibers for a finite endomap. -/
namespace P2A.Defect

open Finset P2A.Core P2A.Core.Fib

variable {X : Type*} [Fintype X] [DecidableEq X] (g : X → X)

/-- The intermediate points over a given final output. -/
def fiber (y : X) : Finset X := univ.filter fun x => g x = y

theorem card_fiber (y : X) : (fiber g y).card = size g ⟨1⟩ y := rfl

/-- Partition the preimages by the point reached after k steps. -/
theorem size_succ (k : ℕ) (y : X) :
    size g ⟨k + 1⟩ y = ∑ u ∈ fiber g y, size g ⟨k⟩ u := by
  let s := univ.filter fun x => g^[k + 1] x = y
  have hm : ∀ x ∈ s, g^[k] x ∈ fiber g y := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (Function.iterate_succ_apply' g k x).symm.trans
      (mem_filter.mp hx).2⟩
  calc
    _ = ∑ _x ∈ s, (1 : ℕ) := by simp [size, s]
    _ = ∑ u ∈ fiber g y, ∑ _x ∈ s.filter (fun x => g^[k] x = u), (1 : ℕ) :=
      (sum_fiberwise_of_maps_to (g := g^[k]) hm (fun _ => (1 : ℕ))).symm
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      have he : s.filter (fun x => g^[k] x = u) = univ.filter (fun x => g^[k] x = u) := by
        ext x
        simp only [s, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨by rw [Function.iterate_succ_apply', h]; exact
          (mem_filter.mp hu).2, h⟩⟩
      simp [he, size]

private theorem size_zero (y : X) : size g ⟨0⟩ y = 1 := by
  have he : univ.filter (fun x => g^[0] x = y) = {y} := by ext; simp
  exact congrArg Finset.card he |>.trans (card_singleton y)

theorem size_cap {M : ℕ} (hM : hasCap g M) (k : ℕ) (y : X) :
    size g ⟨k⟩ y ≤ M ^ k := by
  induction k generalizing y with
  | zero => simp [size_zero]
  | succ k ih =>
    rw [size_succ, pow_succ, Nat.mul_comm]
    exact mass_le _ _ (by rw [card_fiber]; exact hM.2 y) (fun x _ => ih x)

/-- Partition a three-time increment for an arbitrary output cost. -/
theorem sum_delta (k : ℕ) (f : ℕ → ℝ) :
    (∑ y, delta (fiber g y) (size g ⟨k⟩) f) =
      (∑ y, f (size g ⟨k + 1⟩ y)) - (∑ y, f (size g ⟨k⟩ y)) - ∑ y, f (size g ⟨1⟩ y) := by
  simp only [delta, ← size_succ, card_fiber, sum_sub_distrib]
  unfold fiber
  rw [sum_fiberwise univ g (fun u => f (size g ⟨k⟩ u))]
  ring

/-- Each exceptional intermediate point is counted in precisely its own output group. -/
theorem sum_hits (k : ℕ) :
    (∑ y, hits (fiber g y) (size g ⟨k⟩)) = exceptions g ⟨k⟩ := by
  let f (u : X) : ℕ := if size g ⟨k⟩ u ≠ 1 ∧ 2 ≤ size g ⟨1⟩ (g u) then 1 else 0
  calc
    _ = ∑ y, ∑ u ∈ fiber g y, f u := by
      refine sum_congr rfl fun y _ => ?_
      unfold hits
      rw [card_fiber]
      by_cases h : 2 ≤ size g ⟨1⟩ y
      · rw [if_pos h]
        calc
          _ = ∑ u ∈ fiber g y, if size g ⟨k⟩ u ≠ 1 then (1 : ℕ) else 0 := by
            rw [sum_boole, Nat.cast_id]
          _ = _ := sum_congr rfl fun u hu => by simp [f, (mem_filter.mp hu).2, h]
      · rw [if_neg h]
        exact (sum_eq_zero fun u hu => by simp [f, (mem_filter.mp hu).2, h]).symm
    _ = ∑ u, f u := sum_fiberwise univ g f
    _ = _ := by
      unfold f exceptions
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp [bad, branching]

private theorem cast_pairs (n : ℕ) :
    (↑(n * (n - 1)) : ℝ) = n * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ n => simp

theorem sum_weight (M k : ℕ) : (∑ y, weight M (size g ⟨k⟩ y)) = J g M ⟨k⟩ := by
  unfold J collisions deficit bin weight
  rw [sum_sub_distrib, ← mul_sum, sum_boole, Nat.cast_sum]
  simp only [cast_pairs]

theorem sum_weight_delta (M k : ℕ) :
    (∑ y, delta (fiber g y) (size g ⟨k⟩) (weight M)) =
      J g M ⟨k + 1⟩ - J g M ⟨k⟩ - J g M ⟨1⟩ := by
  rw [sum_delta, sum_weight, sum_weight, sum_weight]

/-- Signed defect at a fixed positive depth. All three differences are in ℝ. -/
theorem defect_bounds {M k : ℕ} (hM : hasCap g M) (_hk : 1 ≤ k) :
    (exceptions g ⟨k⟩ : ℝ) / M ≤ J g M ⟨k + 1⟩ - J g M ⟨k⟩ - J g M ⟨1⟩ ∧
    J g M ⟨k + 1⟩ - J g M ⟨k⟩ - J g M ⟨1⟩ ≤
      (M : ℝ)^2 * ((M : ℝ)^(2*k) + 3) * exceptions g ⟨k⟩ := by
  have hb (y : X) := group_bounds (fiber g y) (size g ⟨k⟩) (k := k)
    hM.1 (by rw [card_fiber]; exact hM.2 y) (fun u _ => size_cap g hM k u)
  rw [← sum_weight_delta, ← sum_hits, Nat.cast_sum, mul_sum, div_eq_mul_inv, sum_mul]
  constructor
  · exact sum_le_sum fun y _ => by simpa only [div_eq_mul_inv] using (hb y).1
  · exact sum_le_sum fun y _ => (hb y).2

/-- The multiplier depends on the cap, time and statistic alone. -/
theorem centered_bound {M k : ℕ} (hM : hasCap g M) (_hk : 1 ≤ k) (φ : ℕ → ℝ) :
    |centered g ⟨k + 1⟩ φ - centered g ⟨k⟩ φ - centered g ⟨1⟩ φ| ≤
      statBound M k φ * exceptions g ⟨k⟩ := by
  unfold centered
  rw [← sum_delta g k (fun n => φ n - φ 1), ← sum_hits, Nat.cast_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  exact group_stat (fiber g y) (size g ⟨k⟩) (k := k)
    (by rw [card_fiber]; exact hM.2 y) (fun u _ => size_cap g hM k u) φ

/-- The deficit deviation has the nonpositive sign, even without a cap. -/
theorem deficit_subadditive (k : ℕ) :
    (deficit g ⟨k + 1⟩ : ℝ) ≤ (deficit g ⟨k⟩ : ℝ) + deficit g ⟨1⟩ := by
  change Deficit.G g (k + 1) ≤ Deficit.G g k + Deficit.G g 1
  induction k with
  | zero => simp [Deficit.deficit_zero]
  | succ k ih => linarith [Deficit.loss_decreases g k]

/-- A nonunit fiber can be traced to a nonunit one-step fiber. -/
theorem bad_subset (k : ℕ) :
    bad g ⟨k⟩ ⊆ (range k).biUnion (fun j => (bad g ⟨1⟩).image (g^[j])) := by
  induction k with
  | zero =>
    intro y hy
    exact ((mem_filter.mp hy).2 (size_zero g y)).elim
  | succ k ih =>
    intro y hy
    by_cases h : size g ⟨1⟩ y = 1
    · obtain ⟨x, hx⟩ := card_eq_one.mp ((card_fiber g y).trans h)
      have hxy : g x = y := (mem_filter.mp (show x ∈ fiber g y by simp [hx])).2
      have hbad : x ∈ bad g ⟨k⟩ := by
        refine mem_filter.mpr ⟨mem_univ _, fun he => (mem_filter.mp hy).2 ?_⟩
        rw [size_succ, hx, sum_singleton, he]
      obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp (ih hbad)
      obtain ⟨z, hz, he⟩ := mem_image.mp hjx
      exact mem_biUnion.mpr ⟨j+1, mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)),
        mem_image.mpr ⟨z, hz, by rw [Function.iterate_succ_apply', he, hxy]⟩⟩
    · have hbad : y ∈ bad g ⟨1⟩ := mem_filter.mpr ⟨mem_univ _, h⟩
      exact mem_biUnion.mpr ⟨0, mem_range.mpr (Nat.succ_pos k),
        mem_image.mpr ⟨y, hbad, rfl⟩⟩

end P2A.Defect
