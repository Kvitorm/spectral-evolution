import P2A.CriticalLift
import P2A.IntervalReach

/-! Split ambient critical components by the first differing stack row.
The graph used for reach and criticality is unchanged throughout. -/

namespace P2A.ChainSplit

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open scoped Classical

universe u v

/-- Keep each set meeting the window, in the original order. -/
noncomputable def meeting {X : Type v} (S : Set X) (cs : List (Set X)) :=
  cs.filter (fun C => decide (∃ x ∈ C, x ∈ S))

/-- Distinctness can be carried separately from any ordered pair condition. -/
theorem pairwise_iff {X : Type v} (R : X → X → Prop) (xs : List X) :
    xs.Nodup ∧ xs.Pairwise R ↔ xs.Pairwise (fun x y => x ≠ y ∧ R x y) := by
  change xs.Pairwise (· ≠ ·) ∧ xs.Pairwise R ↔ _
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons, ← ih]
    constructor
    · rintro ⟨⟨a,b⟩,c,d⟩
      exact ⟨fun y hy => ⟨a y hy, c y hy⟩, b, d⟩
    · rintro ⟨a,b,c⟩
      exact ⟨⟨fun y hy => (a y hy).1, b⟩, fun y hy => (a y hy).2, c⟩

variable {A : Type u} [Fintype A] (f : Rule A)

/-- Meeting any first-difference interval is equivalent to containment
for an entire ambient SCC, including when the interval is empty. -/
theorem meet_iff_subset [DecidableEq A] (d r : Depth) (i : ℕ) (h : i + r.val ≤ d.val)
    {C : Set (Pair (Stack f d))} (hc : (machine f d).pairGraph.isSCC C) :
    (∃ x ∈ C, x ∈ kept f d r i h) ↔ C ⊆ kept f d r i h := by
  refine ⟨IntervalReach.contained f d r i h hc, ?_⟩
  intro sub
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc
  exact ⟨x,hx,sub hx⟩

variable (s t : ℕ)

local notation "D" => (Depth.mk (s + t))
local notation "V" => Pair (Stack f D)
local notation "G" => Machine.pairGraph (machine f D)
local notation "L" => kept f D (Depth.mk s) 0 (le_trans (le_of_eq (Nat.zero_add s)) (Nat.le_add_right s t))
local notation "U" => kept f D (Depth.mk t) s (le_refl (s + t))

/-- Row s belongs to the second interval. The row index is zero-based. -/
theorem vertex_cut (x : V) :
    (x ∈ L ↔ (CyclicLayer.first f D x).val < s) ∧
    (x ∈ U ↔ s ≤ (CyclicLayer.first f D x).val) := by
  have hi : (CyclicLayer.first f D x).val < s + t := (CyclicLayer.first f D x).isLt
  simp only [IntervalReach.window, CyclicLayer.prefix_iff]
  change (0 ≤ _ ∧ ¬ 0 + s ≤ _ ↔ _) ∧ (s ≤ _ ∧ ¬ s + t ≤ _ ↔ _)
  omega

variable [DecidableEq A]

/-- Each ambient component meets exactly one of the two intervals. -/
theorem component_cut {C : Set V} (hc : (G).isSCC C) :
    (∃ x ∈ C, x ∈ U) ↔ ¬ (∃ x ∈ C, x ∈ L) := by
  constructor
  · rintro ⟨x, hx, hu⟩ hl
    have sub : C ⊆ L := (meet_iff_subset f D ⟨s⟩ 0 (by change 0+s ≤ s+t; omega) hc).mp hl
    exact (not_lt_of_ge ((vertex_cut f s t x).2.mp hu)) ((vertex_cut f s t x).1.mp (sub hx))
  · intro no
    obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc
    refine ⟨x,hx,(vertex_cut f s t x).2.mpr (le_of_not_gt ?_)⟩
    exact fun lt => no ⟨x,hx,(vertex_cut f s t x).1.mpr lt⟩

/-- Filter by the first s and the last t rows. Both outputs still consist
of whole ambient critical components and inherit every ordered reach. -/
theorem split_chain (cs : List (Set V)) (crit : ∀ C ∈ cs, Critical G C)
    (nd : cs.Nodup) (reach : cs.Pairwise (G).reaches) :
    (meeting L cs).length + (meeting U cs).length = cs.length ∧
    ((∀ C ∈ meeting L cs, Critical G C ∧ C ⊆ L) ∧
      (meeting L cs).Nodup ∧ (meeting L cs).Pairwise (G).reaches) ∧
    ((∀ C ∈ meeting U cs, Critical G C ∧ C ⊆ U) ∧
      (meeting U cs).Nodup ∧ (meeting U cs).Pairwise (G).reaches) := by
  have keep (r : Depth) (i : ℕ) (h : i + r.val ≤ s + t) :
      (∀ C ∈ meeting (kept f D r i h) cs, Critical G C ∧ C ⊆ kept f D r i h) ∧
      (meeting (kept f D r i h) cs).Nodup ∧
      (meeting (kept f D r i h) cs).Pairwise (G).reaches := by
    have sub : (meeting (kept f D r i h) cs).Sublist cs := List.filter_sublist
    refine ⟨?_, nd.sublist sub, reach.sublist sub⟩
    intro C hC
    obtain ⟨mem, hit⟩ := List.mem_filter.mp hC
    have hc := crit C mem
    exact ⟨hc, (meet_iff_subset f D r i h hc.1).mp (by simpa only [decide_eq_true_eq] using hit)⟩
  refine ⟨?_, keep ⟨s⟩ 0 (by change 0+s ≤ s+t; omega), keep ⟨t⟩ s le_rfl⟩
  clear keep nd reach
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    have total := ih (fun B hb => crit B (List.mem_cons_of_mem C hb))
    have side := component_cut f s t (crit C (by simp)).1
    unfold meeting at total ⊢
    by_cases left : ∃ x ∈ C, x ∈ L
    · have right := mt side.mp (not_not.mpr left)
      simp only [List.filter_cons, decide_eq_true_eq, if_pos left, if_neg right, List.length_cons]
      omega
    · have right := side.mpr left
      simp only [List.filter_cons, decide_eq_true_eq, if_neg left, if_pos right, List.length_cons]
      omega

/-- The same split with distinctness and reach in a single pairwise relation. -/
theorem split_pairwise (cs : List (Set V)) (crit : ∀ C ∈ cs, Critical G C)
    (pairs : cs.Pairwise (fun C B => C ≠ B ∧ (G).reaches C B)) :
    (meeting L cs).length + (meeting U cs).length = cs.length ∧
    ((∀ C ∈ meeting L cs, Critical G C ∧ C ⊆ L) ∧
      (meeting L cs).Pairwise (fun C B => C ≠ B ∧ (G).reaches C B)) ∧
    ((∀ C ∈ meeting U cs, Critical G C ∧ C ⊆ U) ∧
      (meeting U cs).Pairwise (fun C B => C ≠ B ∧ (G).reaches C B)) := by
  obtain ⟨nd, reach⟩ := (pairwise_iff (G).reaches cs).mpr pairs
  obtain ⟨len, ⟨cl, pl⟩, cu, pu⟩ := split_chain f s t cs crit nd reach
  exact ⟨len, ⟨cl, (pairwise_iff _ _).mp pl⟩, cu, (pairwise_iff _ _).mp pu⟩

end P2A.ChainSplit
