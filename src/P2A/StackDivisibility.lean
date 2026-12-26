import P2A.TopRestriction
import P2A.LiftFactor
import P2A.LayerTrace

/-! Divisibility for consecutive top layers of the stack graph. Only the passage
to literal layers uses the parameter `TopIdentification`. -/

namespace P2A.StackDivisibility
open P2A.Core P2A.LayerTrace Polynomial
open scoped Classical

noncomputable section
universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- Remove the full power of X from the integer characteristic polynomial
of the induced graph on pairs differing in the first row. -/
def topFactor (t : Depth) (ht : 0 < t.val) : ℤ[X] :=
  IntegerFactor.factor (TopRestriction.graph f t ht).adj

/-- Dropping the last row gives a lift onto the shorter top graph. -/
theorem topFactor_dvd (j : ℕ) (hj : 0 < j) :
    topFactor f ⟨j⟩ hj ∣ topFactor f ⟨j+1⟩ (Nat.succ_pos j) := by
  have drop (t : Depth) (ht : 0 < t.val) :
      topFactor f t ht ∣ topFactor f (TopRestriction.up t) (TopRestriction.positive t) :=
    LiftFactor.factor_dvd (TopRestriction.lift f t ht)
  exact drop ⟨j⟩ hj

/-- The identification required at each positive depth. This is a predicate,
so its proof must be supplied by a caller of the literal-layer results. -/
def TopIdentification : Prop :=
  ∀ (j : ℕ) (hj : 0 < j), topFactor f ⟨j⟩ hj = H f j

theorem H_dvd (h : TopIdentification f) (j : ℕ) (hj : 0 < j) :
    H f j ∣ H f (j+1) := by
  rw [← h j hj, ← h (j+1) (Nat.succ_pos j)]
  exact topFactor_dvd f j hj

/-- The quotient between successive H factors also works for the square. -/
theorem P_sq_dvd (h : TopIdentification f) (j : ℕ) (hj : 0 < j) :
    P f j ^ 2 ∣ P f (j-1) * P f (j+1) := by
  obtain ⟨q, hq⟩ := H_dvd f h j hj
  have hprev := P_succ f (j-1)
  rw [Nat.sub_add_cancel hj] at hprev
  refine ⟨q, ?_⟩
  rw [P_succ f j, hq, pow_two, hprev]
  ac_rfl

theorem P_monic (j : ℕ) : (P f j).Monic := by
  cases j with
  | zero => rw [P_zero]; exact monic_one
  | succ k =>
    rw [P_pos f _ (Nat.succ_pos k)]
    exact (IntegerFactor.factor_spec _).1

/-- The product on the right must be nonzero for multiplicities to add.
This condition also forces the square and the quotient to be nonzero. -/
theorem double_le_of_sq_dvd {a b c : ℂ[X]} (hd : b ^ 2 ∣ a * c) (hne : a * c ≠ 0)
    (z : ℂ) :
    2 * b.rootMultiplicity z ≤ a.rootMultiplicity z + c.rootMultiplicity z := by
  obtain ⟨q, hq⟩ := hd
  rw [pow_two] at hq
  have hn : b * b * q ≠ 0 := by rw [← hq]; exact hne
  rw [← rootMultiplicity_mul hne, hq, rootMultiplicity_mul hn,
    rootMultiplicity_mul (left_ne_zero_of_mul hn), two_mul]
  exact Nat.le_add_right _ _

/-- Algebraic multiplicity in the literal nonzero factor, including zero
multiplicity when the point is absent. -/
def depthMultiplicity (j : ℕ) (z : ℂ) : ℕ :=
  ((P f j).map (Int.castRingHom ℂ)).rootMultiplicity z

/-- Discrete convexity at every fixed nonzero complex point. -/
theorem multiplicity_convex (h : TopIdentification f) (j : ℕ) (hj : 0 < j)
    (z : ℂ) (_hz : z ≠ 0) :
    2 * depthMultiplicity f j z ≤
      depthMultiplicity f (j-1) z + depthMultiplicity f (j+1) z := by
  unfold depthMultiplicity
  apply double_le_of_sq_dvd
  · obtain ⟨q, hq⟩ := P_sq_dvd f h j hj
    refine ⟨q.map (Int.castRingHom ℂ), ?_⟩
    rw [← Polynomial.map_mul, hq, Polynomial.map_mul, Polynomial.map_pow]
  · exact mul_ne_zero ((P_monic f (j-1)).map (Int.castRingHom ℂ)).ne_zero
      ((P_monic f (j+1)).map (Int.castRingHom ℂ)).ne_zero

end
end P2A.StackDivisibility
