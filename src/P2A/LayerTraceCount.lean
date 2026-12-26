import P2A.MarkedTrace
import P2A.RingMerger
import P2A.InternalWalks

/-! First merger on a marked ring and the actual induced graph at each level. -/
namespace P2A.LayerTrace
open P2A.Core
open scoped Classical
noncomputable section

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]
  (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- The level is filtered on vertices. The induced graph retains every internal edge. -/
def levelAdj (j : ℕ) :=
  ((Iterate.Q f t ht).induced {q | (Merger.layer f t q).val = j}).adj

theorem layer_reach ⦃x y : Pair (f.Boundary t)⦄ (h : (Iterate.Q f t ht).reach x y) :
    (Merger.layer f t y).val ≤ (Merger.layer f t x).val := by
  obtain ⟨_, ⟨w⟩⟩ := h
  exact Merger.layer_walk f t ht w

theorem level_diagonal (j n : ℕ) :
    Matrix.trace (levelAdj f t ht j ^ n) =
      ∑ q : Pair (f.Boundary t), if (Merger.layer f t q).val = j then
        ((Iterate.Q f t ht).adj ^ n) q q else 0 :=
  InternalWalks.level_trace (Iterate.Q f t ht) (fun q => (Merger.layer f t q).val)
    (layer_reach f t ht) j n

/-- The common final output permits the cut test to detect global first equality. -/
theorem level_trace (j : Layer t) (n : Width) :
    Matrix.trace (levelAdj f t ht j.val ^ n.val) =
      Fib.collisions (f.onRing n) ⟨j.val⟩ - Fib.collisions (f.onRing n) ⟨j.val - 1⟩ := by
  rw [level_diagonal]
  have hj : j.val - 1 + 1 = j.val := Nat.sub_add_cancel j.pos
  have h := MarkedTrace.marked_first f t ht n (j.val - 1) (hj.le.trans j.le)
    (fun s r => Merger.first f t s r = j.val)
  rw [hj] at h
  refine Eq.trans ?_ (h (fun x z hne he =>
    RingMerger.layer_eq_iff f t ht n x z he hne j.val j.pos j.le))
  -- The generic mark uses classical decidability, the level test uses Nat equality.
  refine Finset.sum_congr rfl fun q _ => ?_
  have same (a : Prop) (d e : Decidable a) (x y : ℕ) :
      @ite ℕ a d x y = @ite ℕ a e x y := by rw [Subsingleton.elim d e]
  exact same _ _ _ _ _

/-- The subtraction in level_trace removes a genuine subset of the collisions. -/
theorem level_add (j : Layer t) (n : Width) :
    Fib.collisions (f.onRing n) ⟨j.val⟩ =
      Fib.collisions (f.onRing n) ⟨j.val - 1⟩ +
        Matrix.trace (levelAdj f t ht j.val ^ n.val) := by
  have part := MarkedTrace.collision_partition (f.onRing n) (j.val - 1)
  rw [MarkedTrace.firstCount_eq_sub, Nat.sub_add_cancel j.pos] at part
  rw [level_trace]
  exact part

theorem full_trace (n : Width) :
    Matrix.trace ((Iterate.Q f t ht).adj ^ n.val) = Fib.collisions (f.onRing n) t :=
  MarkedTrace.true_trace f t ht n

theorem top_add (k : ℕ) (n : Width) :
    Matrix.trace ((Iterate.Q f ⟨k+1⟩ (Nat.succ_pos k)).adj ^ n.val) =
      Fib.collisions (f.onRing n) ⟨k⟩ +
        Matrix.trace (levelAdj f ⟨k+1⟩ (Nat.succ_pos k) (k+1) ^ n.val) :=
  (full_trace f ⟨k+1⟩ (Nat.succ_pos k) n).trans
    (level_add f ⟨k+1⟩ (Nat.succ_pos k) ⟨k+1, Nat.succ_pos k, le_rfl⟩ n)

end
end P2A.LayerTrace
