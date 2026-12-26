import P2A.ConvexClient

/-!
# Stabilization of positive-layer critical counts

Only positive indices participate. The bound is uniform over the layers,
not merely over the layers visible at any one fixed depth.
-/

namespace P2A.StableCounts

open P2A.Core P2A.ComponentSum P2A.CriticalLift
open P2A.CriticalSequence (R c)
open scoped Classical Matrix.Norms.Operator P2A.TopTransport

/-- Minimality compares against every constant tail, even with another value. -/
def FirstTail (a : ℕ → ℕ) (L b : ℕ) : Prop :=
  1 ≤ L ∧ 1 ≤ b ∧ (∀ j, L ≤ j → a j = b) ∧
    ∀ K d, 1 ≤ K → (∀ j, K ≤ j → a j = d) → L ≤ K ∧ b = d

/-- The smallest upper bound is attained. Its first occurrence starts the tail. -/
theorem stabilize (a : ℕ → ℕ)
    (step : ∀ j, 1 ≤ j → 1 ≤ a j ∧ a j ≤ a (j + 1))
    (cap : ∃ B, ∀ j, 1 ≤ j → a j ≤ B) :
    ∃ L b, FirstTail a L b := by
  let b := Nat.find cap
  have bound : ∀ j, 1 ≤ j → a j ≤ b := Nat.find_spec cap
  have pos : 1 ≤ b := (step 1 le_rfl).1.trans (bound 1 le_rfl)
  have hit : ∃ j, 1 ≤ j ∧ a j = b := by
    by_contra missing
    have smaller : ∀ j, 1 ≤ j → a j ≤ b - 1 := by
      intro j hj
      have ne : a j ≠ b := fun h => missing ⟨j, hj, h⟩
      have := bound j hj
      omega
    have bad : b ≤ b - 1 := Nat.find_min' cap smaller
    omega
  let L := Nat.find hit
  have first : 1 ≤ L ∧ a L = b := Nat.find_spec hit
  have tail : ∀ j, L ≤ j → a j = b := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact first.2
    | succ n hn ih =>
      have one := first.1.trans hn
      exact le_antisymm (bound _ (Nat.le_succ_of_le one)) (ih.symm.le.trans (step n one).2)
  refine ⟨L, b, first.1, pos, tail, ?_⟩
  intro K d hK hd
  have eq := (tail (max L K) (le_max_left _ _)).symm.trans (hd _ (le_max_right _ _))
  exact ⟨Nat.find_min' hit ⟨hK, (hd K le_rfl).trans eq.symm⟩, eq⟩

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- Count whole critical SCCs of the stack graph at a compatible layer. -/
noncomputable def stackCount (t : Depth) (j : Layer t) : ℕ :=
  Fintype.card {S : Set (Pair (Cascade.Stack f t)) //
    Critical (Cascade.machine f t).pairGraph S ∧
      AtLevel (fun q => (CyclicLayer.layer f t q).val) j.val S}

/-- Count whole critical SCCs of the literal pair graph at first merger. -/
noncomputable def literalCount (t : Depth) (ht : 0 < t.val) (j : Layer t) : ℕ :=
  Fintype.card {S : Set (Pair (f.Boundary t)) //
    Critical (Iterate.Q f t ht) S ∧
      AtLevel (fun q => (Merger.layer f t q).val) j.val S}

/-- Every positive index occurs at its own depth. -/
theorem diagonal (hR : 0 < R f) (j : ℕ) (hj : 1 ≤ j) :
    stackCount f ⟨j⟩ ⟨j, hj, le_rfl⟩ = c f j :=
  (ConvexClient.counts f hR ⟨j⟩ hj ⟨j, hj, le_rfl⟩).1

/-- The same cap works for actual stack counts and the common sequence. -/
theorem bound_iff (hR : 0 < R f) (B : ℕ) :
    (∀ (t : Depth) (j : Layer t), stackCount f t j ≤ B) ↔
      ∀ j, 1 ≤ j → c f j ≤ B := by
  constructor
  · intro h j hj
    exact (diagonal f hR j hj).symm.le.trans (h _ _)
  · intro h t j
    have ht : 0 < t.val := j.pos.trans_le j.le
    exact (ConvexClient.counts f hR t ht j).1.le.trans (h _ j.pos)

/-- A single first threshold and value work at all ambient depths. -/
def Stable (L b : ℕ) : Prop :=
  FirstTail (c f) L b ∧
    ∀ (t : Depth) (ht : 0 < t.val) (j : Layer t), L ≤ j.val →
      stackCount f t j = b ∧ literalCount f t ht j = b

theorem from_sequence (hR : 0 < R f)
    (cap : ∃ B, ∀ j, 1 ≤ j → c f j ≤ B) :
    ∃ L b, Stable f L b := by
  obtain ⟨L, b, h⟩ := stabilize (c f) (CriticalSequence.bounds f hR) cap
  refine ⟨L, b, h, ?_⟩
  intro t ht j hj
  have both := ConvexClient.counts f hR t ht j
  have eq := h.2.2.1 j.val hj
  exact ⟨both.1.trans eq, both.2.1.trans eq⟩

theorem from_stacks (hR : 0 < R f)
    (cap : ∃ B, ∀ (t : Depth) (j : Layer t), stackCount f t j ≤ B) :
    ∃ L b, Stable f L b := by
  obtain ⟨B, h⟩ := cap
  exact from_sequence f hR ⟨B, (bound_iff f hR B).mp h⟩

end P2A.StableCounts
