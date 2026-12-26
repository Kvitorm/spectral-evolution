import P2A.Walks

/-! Closed ordered pairs for a total deterministic machine. Words are in consumption order. -/
namespace P2A.ClosedPairs
open P2A.Core P2A.Walks

universe u v
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [DecidableEq S]
  (m : Machine S A)

/-- The two starting states may coincide. The target coordinates must differ. -/
def hits (n : ℕ) (s t : S) (q : Pair S) : ℕ :=
  ∑ w : Word A ⟨n⟩, if m.run s w = q.val.1 ∧ m.run t w = q.val.2 then 1 else 0

theorem hits_diag (n : ℕ) (s : S) (q : Pair S) : hits m n s s q = 0 := by
  apply Finset.sum_eq_zero
  intro w _
  exact if_neg fun h => q.property (h.1.symm.trans h.2)

theorem hits_step (n : ℕ) (s t : S) (q : Pair S) :
    hits m (n+1) s t q = ∑ a, hits m n (m.step s a) (m.step t a) q := by
  unfold hits
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  change (if m.run (k := ⟨n+1⟩) s (Fin.cons a w) = q.val.1 ∧
      m.run (k := ⟨n+1⟩) t (Fin.cons a w) = q.val.2 then 1 else 0) = _
  simp [Machine.run, List.ofFn_succ]

/-- Refine the row count to a prescribed endpoint. Each surviving symbol has its own name. -/
theorem entry_count (n : ℕ) (p q : Pair S) :
    (m.pairGraph.adj ^ n) p q = hits m n p.val.1 p.val.2 q := by
  induction n generalizing p with
  | zero =>
    have h : p = q ↔ p.val.1 = q.val.1 ∧ p.val.2 = q.val.2 :=
      ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun e => Subtype.ext (Prod.ext e.1 e.2)⟩
    simp [Matrix.one_apply, hits, Machine.run, h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    rw [outgoing, hits_step]
    let F : Pair S × A → ℕ := fun x =>
      if x.1 = p then hits m n (m.step x.1.val.1 x.2) (m.step x.1.val.2 x.2) q else 0
    trans ∑ x, F x
    · apply Fintype.sum_of_injective (fun e : m.Edge => e.val) Subtype.val_injective
      · intro x hx
        have hh : m.step x.1.val.1 x.2 = m.step x.1.val.2 x.2 := by
          by_contra ne
          exact hx ⟨⟨x, ne⟩, rfl⟩
        simp [F, hh, hits_diag]
      · intro e
        rfl
    · rw [Fintype.sum_prod_type]
      simp [F]

variable {k : ScanLength}

/-- Number of states that return to themselves after consuming w. -/
def fixedCount (w : Word A k) : ℕ :=
  (Finset.univ.filter fun s => m.run s w = s).card

/-- Closure fixes the coordinates separately and preserves their order. -/
def fixedEquiv (w : Word A k) :
    {p : Pair S // m.run p.val.1 w = p.val.1 ∧ m.run p.val.2 w = p.val.2} ≃
      Pair {s : S // m.run s w = s} where
  toFun p := ⟨(⟨p.val.val.1, p.property.1⟩, ⟨p.val.val.2, p.property.2⟩),
    fun h => p.val.property (congrArg Subtype.val h)⟩
  invFun q := ⟨⟨(q.val.1.val, q.val.2.val), fun h => q.property (Subtype.ext h)⟩,
    q.val.1.property, q.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fixedPairs (w : Word A k) :
    (∑ p : Pair S, if m.run p.val.1 w = p.val.1 ∧ m.run p.val.2 w = p.val.2
        then 1 else 0 : ℕ) = fixedCount m w * (fixedCount m w - 1) := by
  rw [← Finset.card_filter, ← Fintype.card_subtype, Fintype.card_congr (fixedEquiv m w),
    pair_count, Fintype.card_subtype]
  rfl

/-- Mark the starting pair, sum over the diagonal, then group by the entire word. -/
theorem trace_closedPairs (k : ScanLength) :
    Matrix.trace (m.pairGraph.adj ^ k.val) =
      ∑ w : Word A k, fixedCount m w * (fixedCount m w - 1) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, entry_count, hits]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => fixedPairs m w

attribute [local instance] P2A.Walks.walkEnum

theorem marked_walks (k : ScanLength) :
    Fintype.card (Σ p, m.pairGraph.Walk p p k.val) =
      ∑ w : Word A k, fixedCount m w * (fixedCount m w - 1) := by
  rw [← trace_pow, trace_closedPairs]

theorem fixedCount_empty (w : Word A ⟨0⟩) : fixedCount m w = Fintype.card S := by
  simp [fixedCount, Machine.run]

theorem trace_zero :
    Matrix.trace (m.pairGraph.adj ^ (0 : ℕ)) =
      Fintype.card S * (Fintype.card S - 1) := by
  rw [← pair_count (S := S)]
  simp [Matrix.trace]

theorem trace_singleton [Subsingleton S] (k : ScanLength) :
    Matrix.trace (m.pairGraph.adj ^ k.val) = 0 := by
  rw [Matrix.trace]
  apply Finset.sum_eq_zero
  intro p _
  exact (p.property (Subsingleton.elim _ _)).elim

end P2A.ClosedPairs
