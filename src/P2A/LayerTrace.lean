import P2A.LayerTraceCount
import P2A.IntegerFactor

/-! Integral factors at equal levels and the complete depth product. -/
namespace P2A.LayerTrace
open P2A.Core Polynomial
open scoped Classical
noncomputable section

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- No inverse scan is used at depth zero. -/
def P (k : ℕ) : ℤ[X] :=
  if h : 0 < k then IntegerFactor.factor (Iterate.Q f ⟨k⟩ h).adj else 1

/-- The reference level j is taken at depth j. Only positive indices occur in the product. -/
def H (j : ℕ) : ℤ[X] :=
  if h : 0 < j then IntegerFactor.factor (levelAdj f ⟨j⟩ h j) else 1

theorem P_zero : P f 0 = 1 := rfl

theorem P_pos (k : ℕ) (hk : 0 < k) :
    P f k = IntegerFactor.factor (Iterate.Q f ⟨k⟩ hk).adj := dif_pos hk

theorem H_pos (j : ℕ) (hj : 0 < j) :
    H f j = IntegerFactor.factor (levelAdj f ⟨j⟩ hj j) := dif_pos hj

/-- The nonzero factor at level j is independent of ambient depth. -/
theorem factor_level (t : Depth) (ht : 0 < t.val) (j : Layer t) :
    IntegerFactor.factor (levelAdj f t ht j.val) = H f j.val := by
  rw [H_pos f j.val j.pos]
  apply IntegerFactor.factor_eq
  intro n hn
  exact (level_trace f t ht j ⟨n, hn⟩).trans
    (level_trace f ⟨j.val⟩ j.pos ⟨j.val, j.pos, le_rfl⟩ ⟨n, hn⟩).symm

/-- Only traces at positive widths are compared, including for the initial step. -/
theorem P_succ (k : ℕ) : P f (k+1) = P f k * H f (k+1) := by
  rw [P_pos f (k+1) (Nat.succ_pos k), H_pos f (k+1) (Nat.succ_pos k)]
  cases k with
  | zero =>
    rw [P_zero, one_mul]
    apply IntegerFactor.factor_eq
    intro n hn
    have h := top_add f 0 ⟨n, hn⟩
    rw [MarkedTrace.collisions_zero] at h
    exact h.trans (zero_add _)
  | succ k =>
    rw [P_pos f k.succ (Nat.succ_pos k)]
    apply IntegerFactor.factor_mul
    intro n hn
    exact (top_add f (k+1) ⟨n, hn⟩).trans
      (congrArg (fun a => a + Matrix.trace (levelAdj f ⟨k+1+1⟩ (Nat.succ_pos (k+1)) (k+1+1) ^ n))
        (full_trace f ⟨k+1⟩ (Nat.succ_pos k) ⟨n, hn⟩).symm)

/-- Shift the range by one to include exactly the positive levels 1 through t. -/
theorem P_prod (t : ℕ) :
    P f t = ∏ i ∈ Finset.range t, H f (i+1) := by
  induction t with
  | zero => rw [P_zero, Finset.range_zero, Finset.prod_empty]
  | succ k ih => rw [P_succ, ih, Finset.prod_range_succ]

/-- Identify the actual factor of the full matrix without the P abbreviation. -/
theorem full_product (t : Depth) (ht : 0 < t.val) :
    IntegerFactor.factor (Iterate.Q f t ht).adj =
      ∏ i ∈ Finset.range t.val, H f (i+1) :=
  (P_pos f t.val ht).symm.trans (P_prod f t.val)

/-- This also applies to levels having no vertices, without any nonempty hypothesis. -/
theorem empty_level (t : Depth) (ht : 0 < t.val) (j : ℕ)
    (he : ∀ q : Pair (f.Boundary t), (Merger.layer f t q).val ≠ j) :
    (∀ n : ℕ, Matrix.trace (levelAdj f t ht j ^ n) = 0) ∧
      IntegerFactor.factor (levelAdj f t ht j) = 1 := by
  constructor
  · intro n
    rw [level_diagonal]
    exact Finset.sum_eq_zero fun q _ => if_neg (he q)
  · letI : IsEmpty ↥({q | (Merger.layer f t q).val = j} : Set (Pair (f.Boundary t))) :=
      ⟨fun q => he q.val q.property⟩
    exact IntegerFactor.factor_empty _

end
end P2A.LayerTrace
