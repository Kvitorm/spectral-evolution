import P2A.RingBoundary
import P2A.ClosedPairs
import P2A.TraceGrowth

/-! Collision counts on marked rings and the growth of their power traces. -/
namespace P2A.RingTrace

open P2A.Core Filter
open scoped Matrix.Norms.Operator ENNReal

universe u
variable {A : Type u}

/-- The marked output word and the scan word have opposite orders. -/
def reversal (n : Width) : RingConfig A n ≃ Word A ⟨n.val⟩ where
  toFun := Walks.reverseWord (k := ⟨n.val⟩)
  invFun := Walks.reverseWord (k := ⟨n.val⟩)
  left_inv := Walks.reverseWord_involutive (k := ⟨n.val⟩)
  right_inv := Walks.reverseWord_involutive (k := ⟨n.val⟩)

variable [Fintype A] [DecidableEq A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- One adjacency for all widths. The states are ordered unequal boundaries. -/
def Q : Matrix (Pair (f.Boundary t)) (Pair (f.Boundary t)) ℕ :=
  (Iterate.scan f t ht).pairGraph.adj

/-- A fiber of size d contributes d(d−1) ordered collisions. Reversal transports
the sum over outputs to the sum over complete scan words, preserving the cut. -/
theorem collisions_trace (n : Width) :
    Fib.collisions (f.onRing n) t = Matrix.trace (Q f t ht ^ n.val) := by
  let m := Iterate.scan f t ht
  let pairs (w : Word A ⟨n.val⟩) :=
    ClosedPairs.fixedCount m w * (ClosedPairs.fixedCount m w - 1)
  calc
    _ = ∑ y : RingConfig A n, pairs (reversal n y) := by
      unfold Fib.collisions
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [RingBoundary.fiber_fixed_count f t ht n y]
      rfl
    _ = ∑ w : Word A ⟨n.val⟩, pairs w := (reversal n).sum_comp pairs
    _ = _ := (ClosedPairs.trace_closedPairs m ⟨n.val⟩).symm

/-- Keep the pointwise fiber bound together with the exact trace formula. -/
theorem cap_and_trace (n : Width) :
    (∀ y, Fib.size (f.onRing n) t y ≤ f.capacity ^ t.val) ∧
    Fib.collisions (f.onRing n) t = Matrix.trace (Q f t ht ^ n.val) :=
  ⟨RingBoundary.fiber_cap f t ht n, collisions_trace f t ht n⟩

/-- Extend by zero at index zero. All positive indices are actual ring widths. -/
def collisionSeq (n : ℕ) : ℕ :=
  if h : 0 < n then Fib.collisions (f.onRing ⟨n, h⟩) t else 0

theorem collisionSeq_zero : collisionSeq f t 0 = 0 := rfl

theorem collisionSeq_width (n : Width) :
    collisionSeq f t n.val = Fib.collisions (f.onRing n) t := by
  simp only [collisionSeq, dif_pos n.pos]

theorem collisionSeq_trace (n : ℕ) (hn : 0 < n) :
    collisionSeq f t n = Matrix.trace (Q f t ht ^ n) :=
  (collisionSeq_width f t ⟨n, hn⟩).trans (collisions_trace f t ht ⟨n, hn⟩)

theorem trace_eventually :
    collisionSeq f t =ᶠ[atTop] fun n : ℕ => Matrix.trace (Q f t ht ^ n) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact collisionSeq_trace f t ht n hn

theorem radius_finite :
    spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix (Q f t ht)) ≠ ∞ :=
  TraceGrowth.radius_finite _

/-- Real nth-root limsup over all positive widths, including any zero terms. -/
theorem collisions_limsup :
    limsup (fun n : ℕ => (collisionSeq f t n : ℝ) ^ (1 / (n : ℝ))) atTop =
      (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix (Q f t ht))).toReal := by
  refine Eq.trans (limsup_congr ?_) (TraceGrowth.trace_limsup (Q f t ht))
  filter_upwards [trace_eventually f t ht] with n hn
  simp only [hn]

end P2A.RingTrace
