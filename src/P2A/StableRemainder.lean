import P2A.ChainRate
import P2A.StableCounts

/-! Counting the part of a stack chain below a remaining-depth threshold. -/
namespace P2A.StableRemainder

open P2A.Core P2A.Cascade P2A.CyclicLayer P2A.CriticalLift P2A.LiftChains
open P2A.CriticalSequence (c)
open P2A.ChainRate (H)
open scoped Classical

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : ℕ)

local notation "Vert" => (Pair (Stack f (Depth.mk t)))

/-- Remaining depth of a component. Empty sets get a harmless zero. -/
noncomputable def remaining (C : Set Vert) : ℕ :=
  if h : C.Nonempty then (layer f (Depth.mk t) h.choose).val else 0

variable [DecidableEq A]
local notation "G" => (Machine.pairGraph (machine f (Depth.mk t)))

/-- The choice of vertex is immaterial on an SCC. -/
theorem remaining_eq {C : Set Vert} (hc : (G).isSCC C) {x : Vert} (hx : x ∈ C) :
    remaining f t C = (layer f (Depth.mk t) x).val := by
  have ne : C.Nonempty := ⟨x, hx⟩
  unfold remaining
  rw [dif_pos ne]
  exact layer_component f (Depth.mk t) hc ne.choose_spec hx

/-- Count all early layers, excluding zero and the threshold itself. -/
noncomputable def K (L : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico 1 L, c f j

variable {cs : List (Set (Pair (Stack f (Depth.mk t))))}

/-- Charge each distinct entry to its fibre in any prescribed set of levels. -/
theorem capacity (hR : 0 < CriticalSequence.R f) (ht : 1 ≤ t)
    (S : Finset ℕ) (valid : ∀ j ∈ S, 1 ≤ j ∧ j ≤ t)
    (hc : Chain G cs) (cover : ∀ C ∈ cs, remaining f t C ∈ S) :
    cs.length ≤ ∑ j ∈ S, c f j := by
  let F := cs.toFinset
  have part : F.card = ∑ j ∈ S, (F.filter fun C => remaining f t C = j).card :=
    Finset.card_eq_sum_card_fiberwise (f := remaining f t)
      (fun C hC => cover C (List.mem_toFinset.mp hC))
  rw [← List.toFinset_card_of_nodup hc.2.1, part]
  refine Finset.sum_le_sum ?_
  intro j hj
  let k : Layer (Depth.mk t) := ⟨j, (valid j hj).1, (valid j hj).2⟩
  let T := F.filter fun C => remaining f t C = j
  let classes := {C : Set Vert // Critical G C ∧
    ComponentSum.AtLevel (fun q => (layer f (Depth.mk t) q).val) j C}
  have mem : ∀ C : T, Critical G C.val ∧
      ComponentSum.AtLevel (fun q => (layer f (Depth.mk t) q).val) j C.val := by
    intro C
    obtain ⟨hC, eq⟩ := Finset.mem_filter.mp C.property
    have crit := hc.1 C.val (List.mem_toFinset.mp hC)
    exact ⟨crit, fun x hx => (remaining_eq f t crit.1 hx).symm.trans eq⟩
  let emb : T → classes := fun C => ⟨C.val, mem C⟩
  have inj : Function.Injective emb := by
    intro C D he
    exact Subtype.ext (congrArg (fun z : classes => z.val) he)
  have count : StableCounts.stackCount f (Depth.mk t) k = c f j :=
    (ConvexClient.counts f hR (Depth.mk t) ht k).1
  calc
    T.card = Fintype.card T := (Fintype.card_coe T).symm
    _ ≤ StableCounts.stackCount f (Depth.mk t) k := Fintype.card_le_of_injective emb inj
    _ = c f j := count

/-- Every chain loses at most K entries below the threshold. -/
theorem early_bound (hR : 0 < CriticalSequence.R f) (L : ℕ)
    (hL : 1 ≤ L) (fit : L ≤ t) (hc : Chain G cs) :
    (cs.filter fun C => decide (remaining f t C < L)).length ≤ K f L := by
  have sub : (cs.filter fun C => decide (remaining f t C < L)).Sublist cs :=
    List.filter_sublist
  apply capacity f t hR (hL.trans fit) (Finset.Ico 1 L)
  · intro j hj
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hj
    exact ⟨lo, hi.le.trans fit⟩
  · exact ⟨fun C h => hc.1 C (sub.subset h), hc.2.1.sublist sub, hc.2.2.sublist sub⟩
  · intro C h
    obtain ⟨hC, low⟩ := List.mem_filter.mp h
    have scc := (hc.1 C hC).1
    obtain ⟨x, hx⟩ := LiftReach.scc_nonempty scc
    refine Finset.mem_Ico.mpr ⟨?_, of_decide_eq_true low⟩
    rw [remaining_eq f t scc hx]
    exact (layer f (Depth.mk t) x).pos

/-- The layer partition on critical classes, in zero-based coordinates. -/
theorem unique_layer {C : Set Vert} (hc : Critical G C) :
    ∃! j : ℕ, 1 ≤ j ∧ j ≤ t ∧
      ∀ x ∈ C, j = t - (first f (Depth.mk t) x).val := by
  obtain ⟨x, hx⟩ := LiftReach.scc_nonempty hc.1
  have eq := remaining_eq f t hc.1 hx
  refine ⟨remaining f t C, ⟨?_, ?_, fun y hy => remaining_eq f t hc.1 hy⟩, ?_⟩
  · rw [eq]
    exact (layer f (Depth.mk t) x).pos
  · rw [eq]
    exact (layer f (Depth.mk t) x).le
  · intro j hj
    exact (hj.2.2 x hx).trans eq.symm

theorem offset_iff {C : Set Vert} (hc : Critical G C) {x : Vert} (hx : x ∈ C)
    (L : ℕ) (fit : L ≤ t) :
    L ≤ remaining f t C ↔ (first f (Depth.mk t) x).val ≤ t-L := by
  rw [remaining_eq f t hc.1 hx]
  change L ≤ t - (first f (Depth.mk t) x).val ↔ _
  have bound : (first f (Depth.mk t) x).val < t := (first f (Depth.mk t) x).isLt
  omega

/-- Layer capacity applies even to a layer above the chosen threshold. -/
theorem layer_bound (hR : 0 < CriticalSequence.R f) (j : ℕ)
    (hj : 1 ≤ j) (fit : j ≤ t) (hc : Chain G cs) :
    (cs.filter fun C => decide (remaining f t C = j)).length ≤ c f j := by
  let ds := cs.filter fun C => decide (remaining f t C = j)
  have sub : ds.Sublist cs := List.filter_sublist
  have ch : Chain G ds :=
    ⟨fun C h => hc.1 C (sub.subset h), hc.2.1.sublist sub, hc.2.2.sublist sub⟩
  have bd := capacity f t hR (hj.trans fit) {j}
    (by intro k hk; obtain rfl := Finset.mem_singleton.mp hk; exact ⟨hj, fit⟩)
    ch (fun _ h => Finset.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp h).2))
  simpa only [Finset.sum_singleton] using bd

/-- Keep entries of remaining depth at least L, in chain order. -/
noncomputable def stablePart (L : ℕ) (ds : List (Set Vert)) :=
  ds.filter fun C => decide (L ≤ remaining f t C)

theorem filtered (L : ℕ) (hc : Chain G cs) :
    Chain G (stablePart f t L cs) ∧
      (∀ C ∈ stablePart f t L cs, L ≤ remaining f t C) ∧
      (stablePart f t L cs).length +
        (cs.filter fun C => decide (remaining f t C < L)).length = cs.length := by
  have sub : (stablePart f t L cs).Sublist cs := List.filter_sublist
  refine ⟨⟨fun C h => hc.1 C (sub.subset h), hc.2.1.sublist sub, hc.2.2.sublist sub⟩,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2, ?_⟩
  clear sub hc
  unfold stablePart
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    by_cases p : L ≤ remaining f t C
    · simp only [List.filter_cons, decide_eq_true_eq, p, if_true,
        Nat.not_lt.mpr p, if_false, List.length_cons]
      omega
    · simp only [List.filter_cons, decide_eq_true_eq, p, if_false,
        Nat.lt_of_not_ge p, if_true, List.length_cons]
      omega

/-- The empty list ensures this maximum is always attained. -/
noncomputable def M (L : ℕ) : ℕ :=
  Nat.findGreatest (fun k => ∃ ds, Chain G ds ∧
    (∀ C ∈ ds, L ≤ remaining f t C) ∧ ds.length = k) (maximum G)

theorem stable_max (L : ℕ) :
    (∃ ds, Chain G ds ∧ (∀ C ∈ ds, L ≤ remaining f t C) ∧
      ds.length = M f t L ∧ stablePart f t L ds = ds) ∧
    (∀ ds, Chain G ds → (∀ C ∈ ds, L ≤ remaining f t C) → ds.length ≤ M f t L) ∧
    (∀ ds, Chain G ds → (stablePart f t L ds).length ≤ M f t L) := by
  let P := fun k => ∃ ds, Chain G ds ∧ (∀ C ∈ ds, L ≤ remaining f t C) ∧ ds.length = k
  have base : P 0 := ⟨[], nil_chain G, by simp, rfl⟩
  have att : P (M f t L) := Nat.findGreatest_spec (Nat.zero_le (maximum G)) base
  have upper : ∀ ds, Chain G ds → (∀ C ∈ ds, L ≤ remaining f t C) → ds.length ≤ M f t L :=
    fun ds ch ok => Nat.le_findGreatest (le_maximum ch) (show P ds.length from ⟨ds, ch, ok, rfl⟩)
  obtain ⟨ds, ch, ok, len⟩ := att
  refine ⟨⟨ds, ch, ok, len, ?_⟩, upper, ?_⟩
  · exact List.filter_eq_self.mpr (fun C h => decide_eq_true (ok C h))
  · intro es he
    have part := filtered f t L he
    exact upper _ part.1 part.2.1

/-- No constancy of the later critical counts is needed for this estimate. -/
theorem bounds (hR : 0 < CriticalSequence.R f) (L : ℕ)
    (hL : 1 ≤ L) (fit : L ≤ t) :
    M f t L ≤ H f t ∧ H f t ≤ M f t L + K f L := by
  rw [ChainRate.at_pos f t (hL.trans fit)]
  obtain ⟨⟨ds, ch, _, len, _⟩, _, upper⟩ := stable_max f t L
  refine ⟨len ▸ le_maximum ch, ?_⟩
  obtain ⟨es, he, total⟩ := maximum_attained G
  rw [← total, ← (filtered f t L he).2.2]
  exact Nat.add_le_add (upper es he) (early_bound f t hR L hL fit he)

/-- Transfer only at the specified nonnegative budget, conditional on
the independent identification of the walk value. -/
theorem budget_bounds (hR : 0 < CriticalSequence.R f) (L : ℕ)
    (hL : 1 ≤ L) (fit : L ≤ t) (B : ℕ → ℕ) (ident : B (t-L) = M f t L) :
    B (t-L) ≤ H f t ∧ H f t ≤ B (t-L) + K f L := by
  rw [ident]
  exact bounds f t hR L hL fit

end P2A.StableRemainder
