import P2A.ClosedPairs
import P2A.RingBoundary

/-! Marked diagonal counts, ordered collisions and first agreement. -/
namespace P2A.MarkedTrace
open P2A.Core
open scoped Classical

universe u v

/-- Apply the same equivalence on both tracks, retaining order and distinctness. -/
def pairCongr {X : Type u} {Y : Type v} (e : X ≃ Y) : Pair X ≃ Pair Y where
  toFun p := ⟨(e p.val.1, e p.val.2), fun h => p.property (e.injective h)⟩
  invFun p := ⟨(e.symm p.val.1, e.symm p.val.2), fun h => p.property (e.symm.injective h)⟩
  left_inv _ := Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv _ := Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

/-- Recover the unique output from the first track. -/
def fiberPairs {X : Type u} (g : X → X) :
    (Σ y : X, Pair {x : X // g x = y}) ≃
      {p : X × X // p.1 ≠ p.2 ∧ g p.1 = g p.2} where
  toFun a := ⟨(a.2.val.1.val, a.2.val.2.val),
    fun h => a.2.property (Subtype.ext h),
    a.2.val.1.property.trans a.2.val.2.property.symm⟩
  invFun p := ⟨g p.val.1, ⟨(⟨p.val.1, rfl⟩, ⟨p.val.2, p.property.2.symm⟩),
    fun h => p.property.1 (congrArg Subtype.val h)⟩⟩
  left_inv := by
    rintro ⟨y, ⟨⟨⟨x, hx⟩, ⟨z, hz⟩⟩, h⟩⟩
    subst y
    rfl
  right_inv _ := rfl

theorem sum_selected {X : Type u} [Fintype X] (p : X → Prop) [DecidablePred p]
    (W : X → ℕ) :
    (∑ x : {x // p x}, W x.val) = ∑ x : X, if p x then W x else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (p := p) _ (by simp) W).symm

section Finite
variable {X : Type u} [Fintype X] [DecidableEq X] (g : X → X)

/-- Flatten the output index without losing the order of the two inputs. -/
theorem fiber_sum (W : X → X → ℕ) :
    (∑ y : X, ∑ p : Pair {x : X // g x = y}, W p.val.1.val p.val.2.val) =
      ∑ x : X, ∑ z : X, if x ≠ z ∧ g x = g z then W x z else 0 := by
  let K := fun p : X × X => W p.1 p.2
  let P := fun p : X × X => p.1 ≠ p.2 ∧ g p.1 = g p.2
  calc
    _ = ∑ a : (Σ y : X, Pair {x : X // g x = y}), K ((fiberPairs g) a).val :=
      (Fintype.sum_sigma' (fun (y : X) (p : Pair {x : X // g x = y}) =>
        W p.val.1.val p.val.2.val)).symm
    _ = ∑ p : {p // P p}, K p.val := (fiberPairs g).sum_comp (fun p => K p.val)
    _ = ∑ p : X × X, if P p then K p else 0 := sum_selected P K
    _ = _ := Fintype.sum_prod_type _

/-- Unrestricted ordered iterated collisions, including the identity iterate. -/
theorem ordered_collisions (t : Depth) :
    (∑ x : X, ∑ z : X, if x ≠ z ∧ g^[t.val] x = g^[t.val] z then 1 else 0 : ℕ) =
      Fib.collisions g t := by
  rw [← fiber_sum (g^[t.val]) (fun _ _ => 1)]
  unfold Fib.collisions
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Walks.pair_count,
    Fintype.card_subtype]
  rfl

theorem collisions_zero : Fib.collisions g ⟨0⟩ = 0 := by
  rw [← ordered_collisions]
  simp

/-- Pairs which meet on step k+1 and were unequal on step k. -/
def firstCount (k : ℕ) : ℕ :=
  ∑ x : X, ∑ z : X,
    if x ≠ z ∧ g^[k+1] x = g^[k+1] z ∧ g^[k] x ≠ g^[k] z then 1 else 0

theorem collision_partition (k : ℕ) :
    Fib.collisions g ⟨k+1⟩ = Fib.collisions g ⟨k⟩ + firstCount g k := by
  rw [← ordered_collisions, ← ordered_collisions, firstCount, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : g^[k] x = g^[k] z
  · have e : g^[k+1] x = g^[k+1] z := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h]
    simp [h, e]
  · simp [h]

theorem firstCount_eq_sub (k : ℕ) :
    firstCount g k = Fib.collisions g ⟨k+1⟩ - Fib.collisions g ⟨k⟩ := by
  rw [collision_partition, Nat.add_sub_cancel_left]

/-- A later ambient agreement is redundant for first mergers. -/
theorem ambient_first (k t : ℕ) (hkt : k + 1 ≤ t) :
    (∑ x : X, ∑ z : X, if x ≠ z ∧ g^[t] x = g^[t] z ∧
      g^[k+1] x = g^[k+1] z ∧ g^[k] x ≠ g^[k] z then 1 else 0 : ℕ) =
      Fib.collisions g ⟨k+1⟩ - Fib.collisions g ⟨k⟩ := by
  rw [← firstCount_eq_sub, firstCount]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases h : g^[k+1] x = g^[k+1] z
  · have e : g^[t] x = g^[t] z := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkt
      rw [hd, Nat.add_comm (k+1) d, Function.iterate_add]
      exact congrArg (g^[d]) h
    simp only [e, true_and]
  · simp only [h, false_and, and_false, if_false]

end Finite

section Ring
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) (t : Depth)
  (ht : 0 < t.val) (n : Width)

/-- For one output, the two fixed states are literally the cuts of the two inputs. -/
theorem fixed_weight (y : RingConfig A n) (W : f.Boundary t → f.Boundary t → ℕ) :
    (∑ q : Pair (f.Boundary t),
      if (Iterate.scan f t ht).run q.val.1 (RingBoundary.labels n y) = q.val.1 ∧
         (Iterate.scan f t ht).run q.val.2 (RingBoundary.labels n y) = q.val.2
      then W q.val.1 q.val.2 else 0) =
    ∑ p : Pair (RingBoundary.Fiber f t n y),
      W (RingBoundary.cut f t n p.val.1.val 0) (RingBoundary.cut f t n p.val.2.val 0) := by
  let m := Iterate.scan f t ht
  let w := RingBoundary.labels n y
  let P := fun q : Pair (f.Boundary t) => m.run q.val.1 w = q.val.1 ∧ m.run q.val.2 w = q.val.2
  let K := fun q : Pair (f.Boundary t) => W q.val.1 q.val.2
  let e := (pairCongr (RingBoundary.fiberEquiv f t ht n y)).trans
    (ClosedPairs.fixedEquiv m w).symm
  exact (sum_selected P K).symm.trans (e.sum_comp (fun q => K q.val)).symm

/-- Diagonal weights at the marked origin, with natural multiplicities. -/
theorem diagonal_weight (W : f.Boundary t → f.Boundary t → ℕ) :
    (∑ q : Pair (f.Boundary t),
      ((Iterate.scan f t ht).pairGraph.adj ^ n.val) q q * W q.val.1 q.val.2) =
    ∑ x : RingConfig A n, ∑ z : RingConfig A n,
      if x ≠ z ∧ f.ringAt n t x = f.ringAt n t z then
        W (RingBoundary.cut f t n x 0) (RingBoundary.cut f t n z 0) else 0 := by
  let rev : RingConfig A n ≃ Word A ⟨n.val⟩ :=
    ⟨RingBoundary.labels n, Walks.reverseWord (k := ⟨n.val⟩),
      Walks.reverseWord_involutive (k := ⟨n.val⟩),
      Walks.reverseWord_involutive (k := ⟨n.val⟩)⟩
  let K := fun x z => W (RingBoundary.cut f t n x 0) (RingBoundary.cut f t n z 0)
  let m := Iterate.scan f t ht
  let B := fun w : Word A ⟨n.val⟩ => ∑ q : Pair (f.Boundary t),
    if m.run q.val.1 w = q.val.1 ∧ m.run q.val.2 w = q.val.2 then W q.val.1 q.val.2 else 0
  calc
    _ = ∑ w, B w := by
      simp only [ClosedPairs.entry_count, ClosedPairs.hits, Finset.sum_mul, ite_mul,
        one_mul, zero_mul]
      exact Finset.sum_comm
    _ = ∑ y, B (rev y) := (rev.sum_comp B).symm
    _ = ∑ y, ∑ p : Pair (RingBoundary.Fiber f t n y), K p.val.1.val p.val.2.val :=
      Finset.sum_congr rfl fun y _ => fixed_weight f t ht n y W
    _ = _ := fiber_sum (f.ringAt n t) K

/-- Predicate form. The mark can distinguish the two orientations. -/
theorem marked_trace (H : f.Boundary t → f.Boundary t → Prop) :
    (∑ q : Pair (f.Boundary t),
      if H q.val.1 q.val.2 then ((Iterate.scan f t ht).pairGraph.adj ^ n.val) q q else 0) =
    ∑ x : RingConfig A n, ∑ z : RingConfig A n,
      if x ≠ z ∧ f.ringAt n t x = f.ringAt n t z ∧
        H (RingBoundary.cut f t n x 0) (RingBoundary.cut f t n z 0) then 1 else 0 := by
  simpa only [mul_ite, mul_one, mul_zero, ite_and] using
    diagonal_weight f t ht n (fun a b => if H a b then 1 else 0)

/-- Without a mark the ring sum is the ordered collision count, also at time zero. -/
theorem ring_collisions :
    (∑ x : RingConfig A n, ∑ z : RingConfig A n,
      if x ≠ z ∧ f.ringAt n t x = f.ringAt n t z then 1 else 0 : ℕ) =
        Fib.collisions (f.onRing n) t :=
  ordered_collisions (f.onRing n) t

theorem true_trace :
    (∑ q : Pair (f.Boundary t), ((Iterate.scan f t ht).pairGraph.adj ^ n.val) q q) =
      Fib.collisions (f.onRing n) t := by
  rw [← ring_collisions]
  simpa only [if_true, and_true] using marked_trace f t ht n (fun _ _ => True)

/-- Interface for layer marks. Only their values on distinct coimages are needed.
Agreement of a concrete projection with this test is a separate hypothesis. -/
theorem marked_first (k : ℕ) (hkt : k + 1 ≤ t.val)
    (H : f.Boundary t → f.Boundary t → Prop)
    (hH : ∀ x z : RingConfig A n, x ≠ z → f.ringAt n t x = f.ringAt n t z →
      (H (RingBoundary.cut f t n x 0) (RingBoundary.cut f t n z 0) ↔
        f.ringAt n ⟨k+1⟩ x = f.ringAt n ⟨k+1⟩ z ∧ f.ringAt n ⟨k⟩ x ≠ f.ringAt n ⟨k⟩ z)) :
    (∑ q : Pair (f.Boundary t),
      if H q.val.1 q.val.2 then ((Iterate.scan f t ht).pairGraph.adj ^ n.val) q q else 0) =
      Fib.collisions (f.onRing n) ⟨k+1⟩ - Fib.collisions (f.onRing n) ⟨k⟩ := by
  rw [marked_trace, ← ambient_first (f.onRing n) k t.val hkt]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  apply if_congr _ rfl rfl
  exact ⟨fun h => ⟨h.1, h.2.1, (hH x z h.1 h.2.1).mp h.2.2⟩,
         fun h => ⟨h.1, h.2.1, (hH x z h.1 h.2.1).mpr h.2.2⟩⟩

end Ring
end P2A.MarkedTrace
