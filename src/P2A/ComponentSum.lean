import P2A.InternalWalks
import P2A.IntegerFactor

/-! Positive traces of level graphs, grouped by cyclic strongly connected components. -/

namespace P2A.ComponentSum

open P2A.Core
open scoped Classical

universe u v w t
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- An index is the entire vertex set, never a choice of basepoint. -/
abbrev Classes := {C : Set V // G.cyclic C}

/-- All vertices of a component lie in the specified level. -/
def AtLevel (r : V → ℕ) (j : ℕ) (C : Set V) : Prop := ∀ x ∈ C, r x = j

abbrev LevelClasses (r : V → ℕ) (j : ℕ) :=
  {C : Classes G // AtLevel r j C.val}

/-- A single representative suffices by mutual reachability. -/
theorem atLevel_iff (r : V → ℕ) (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x)
    {C : Set V} (hC : G.isSCC C) {x : V} (hx : x ∈ C) (j : ℕ) :
    AtLevel r j C ↔ r x = j := by
  refine ⟨fun h => h x hx, fun h y hy => ?_⟩
  exact (le_antisymm (hr (PeriodSupport.same_scc G hC hx hy))
    (hr (PeriodSupport.same_scc G hC hy hx))).trans h

variable [DecidableEq V]

/-- A transient vertex cannot support any positive diagonal term. -/
theorem diagonal_zero (x : V) (ht : ¬ G.cyclic (G.component x)) {n : ℕ} (hn : 0 < n) :
    (G.adj ^ n) x x = 0 := by
  by_contra h
  obtain ⟨p⟩ := (InternalWalks.pow_pos_iff G x x n).mp (Nat.pos_of_ne_zero h)
  have hx : x ∈ G.component x := ⟨LiftReach.self_reach G x, LiftReach.self_reach G x⟩
  exact ht (InternalWalks.cyclic_of_walk G ⟨x, rfl⟩ hx hx hn p)

/-- Every positive closed walk of this level contributes to exactly one internal trace. -/
theorem trace_components (r : V → ℕ) (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x)
    (j : ℕ) {n : ℕ} (hn : 0 < n) :
    Matrix.trace ((G.induced {x | r x = j}).adj ^ n) =
      ∑ C : LevelClasses G r j, Matrix.trace ((G.induced C.val.val).adj ^ n) := by
  rw [InternalWalks.level_trace G r hr j n]
  have expand (C : LevelClasses G r j) :=
    InternalWalks.scc_trace G C.val.property.1 n
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hj : r x = j
  · rw [if_pos hj]
    by_cases hc : G.cyclic (G.component x)
    · have hx : x ∈ G.component x := ⟨LiftReach.self_reach G x, LiftReach.self_reach G x⟩
      let D : LevelClasses G r j := ⟨⟨G.component x, hc⟩, (atLevel_iff G r hr hc.1 hx j).mpr hj⟩
      rw [Finset.sum_eq_single D]
      · exact (if_pos (show x ∈ D.val.val from hx)).symm
      · intro C _ hne
        exact if_neg fun h => hne (Subtype.ext (Subtype.ext
          (LiftReach.scc_eq_component C.val.property.1 h)))
      · exact fun h => False.elim (h (Finset.mem_univ D))
    · simp [diagonal_zero G x hc hn]
  · rw [if_neg hj]
    exact (Finset.sum_eq_zero fun C _ => if_neg fun h => hj (C.property x h)).symm

variable {W : Type w} {F : Type t} [Fintype W] [Fintype F] [DecidableEq W]
  (H : Graph W F)

/-- Only corresponding cyclic classes need to agree on the chosen level.
The other classes need no trace comparison. -/
theorem transfer_trace (r : V → ℕ) (s : W → ℕ)
    (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x) (hs : ∀ ⦃x y⦄, H.reach x y → s y ≤ s x)
    (j k : ℕ) (e : Classes G ≃ Classes H)
    (hlevel : ∀ C : Classes G, AtLevel r j C.val ↔ AtLevel s k (e C).val)
    {n : ℕ} (hn : 0 < n)
    (htrace : ∀ C : Classes G, AtLevel r j C.val →
      Matrix.trace ((G.induced C.val).adj ^ n) =
      Matrix.trace ((H.induced (e C).val).adj ^ n)) :
    Matrix.trace ((G.induced {x | r x = j}).adj ^ n) =
    Matrix.trace ((H.induced {y | s y = k}).adj ^ n) := by
  rw [trace_components G r hr j hn, trace_components H s hs k hn]
  exact Fintype.sum_equiv (Equiv.subtypeEquiv e hlevel) _ _ fun C => htrace C.val C.property

/-- Equality for all positive lengths recovers the integer characteristic factors
after removing powers of the variable. The level sizes may differ. -/
theorem transfer_factor (r : V → ℕ) (s : W → ℕ)
    (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x) (hs : ∀ ⦃x y⦄, H.reach x y → s y ≤ s x)
    (j k : ℕ) (e : Classes G ≃ Classes H)
    (hlevel : ∀ C : Classes G, AtLevel r j C.val ↔ AtLevel s k (e C).val)
    (htrace : ∀ C : Classes G, AtLevel r j C.val → ∀ n : ℕ, 0 < n →
      Matrix.trace ((G.induced C.val).adj ^ n) =
      Matrix.trace ((H.induced (e C).val).adj ^ n)) :
    IntegerFactor.factor (G.induced {x | r x = j}).adj =
    IntegerFactor.factor (H.induced {y | s y = k}).adj :=
  IntegerFactor.factor_eq _ _ fun n hn =>
    transfer_trace G H r s hr hs j k e hlevel hn (fun C hC => htrace C hC n hn)

end P2A.ComponentSum
