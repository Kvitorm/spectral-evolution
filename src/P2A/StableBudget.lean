import P2A.StableLinkOrder
import P2A.PositionWalk
import P2A.StableRemainder

/-! # Stable visits and the minimum-gap budget

Coordinates are zero-based. The objective counts visits, including the
first. The height compared below is the maximum critical chain length.
-/

namespace P2A.StableBudget
open P2A.Core P2A.Cascade P2A.CriticalLift P2A.StableLinkOrder
open scoped Classical

universe u v
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t L b : ℕ) (hp : 0 < CriticalSequence.R f) (st : StableCounts.Stable f L b)

local notation "T" => (Depth.mk t)
local notation "Ty" => (StableTypes.family f (Depth.mk L) L)
local notation "W" => (StableLinkOrder.link f L)
local notation "G" => (Machine.pairGraph (machine f T))
local notation "V" => (Pair (Stack f T))
local notation "P" => (places f T L)
local notation "R" => (rep f T L b hp st)

include st in
theorem type_card : Fintype.card ↥Ty = b := by
  have hl : 0 < L := st.1.1
  have eq := (st.2 ⟨L⟩ hl ⟨L,hl,le_rfl⟩ le_rfl).1
  unfold StableCounts.stackCount at eq
  rw [← Nat.card_eq_fintype_card] at eq ⊢
  exact eq

include st in
theorem inhabited_types : Nonempty ↥Ty :=
  Fintype.card_pos_iff.mp ((type_card f L b st).symm ▸ (show 0 < b from st.1.2.1))

include hp st in
theorem strict_zero : PositionWalk.StrictZero W :=
  ⟨zero_irrefl f L b hp st,fun _ _ _ => zero_trans f L b hp st⟩

include hp st in
theorem additive : PositionWalk.Adds W :=
  fun _ _ _ _ _ => link_add f L b hp st

include hp st in
/-- The actual graph has attained minimum costs and a finite free-edge rank. -/
theorem graph :
    PositionWalk.Minimum W (PositionWalk.cost W) ∧
    BudgetWalk.Ranked (PositionWalk.cost W)
      (PositionWalk.rank W (strict_zero f L b hp st)) :=
  ⟨PositionWalk.minimum W,PositionWalk.ranked W (strict_zero f L b hp st)⟩

theorem edge (a d : ↥Ty) (g : ℕ) :
    PositionWalk.cost W a d = some g ↔ W a d g ∧ ∀ k, W a d k → g ≤ k :=
  PositionWalk.exact_cost W a d g

/-! ## From type positions to the link order -/

theorem fits (fit : L ≤ t) (p : ℕ × ↥Ty) : p ∈ P ↔ p.1 ≤ t-L := by
  change p.1 + L ≤ t ↔ _
  omega

theorem before_step (p q : ↥P) :
    Before f T L p q ↔ PositionWalk.Step W p.val q.val := Iff.rfl

theorem before_list (ps : List ↥P) :
    ps.Pairwise (Before f T L) ↔
      (ps.map Subtype.val).Pairwise (PositionWalk.Step W) := by
  rw [List.pairwise_map]
  exact Iff.rfl

/-- For a critical component the single remaining-layer test is exact. -/
theorem stable_remaining {C : Set V} (hc : Critical G C) :
    C ∈ stable f T L ↔ L ≤ StableRemainder.remaining f t C := by
  constructor
  · intro hs
    obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc.1
    rw [StableRemainder.remaining_eq f t hc.1 hx]
    exact hs.2 x hx
  · intro le
    refine ⟨hc,?_⟩
    intro x hx
    rw [StableRemainder.remaining_eq f t hc.1 hx] at le
    exact le

/-! ## Encode the given sequence, without replacing it by a cheaper walk -/

theorem attach_list {X : Type v} (S : Set X) (xs : List X)
    (inside : ∀ x ∈ xs, x ∈ S) :
    ∃ ps : List ↥S, ps.map Subtype.val = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ps,e⟩ := ih (fun y hy => inside y (List.mem_cons_of_mem _ hy))
    exact ⟨⟨x,inside x List.mem_cons_self⟩ :: ps,congrArg (x :: ·) e⟩

theorem route_positions {Y : Type v} [Fintype Y] [Nonempty Y]
    (rel : Y → Y → ℕ → Prop) (add : PositionWalk.Adds rel)
    (S : Set (ℕ × Y)) {m : ℕ} (fit : ∀ x, x ∈ S ↔ x.1 ≤ m)
    {x z : ℕ × Y} {xs : List (ℕ × Y)} (r : PositionWalk.Route rel z x xs)
    (le : ∀ y ∈ x :: xs, y.1 ≤ m) :
    ∃ ps : List ↥S, ps.map Subtype.val = x :: xs ∧
      ps.Pairwise (fun a d => PositionWalk.Step rel a.val d.val) := by
  obtain ⟨ps,e⟩ := attach_list S (x :: xs) (fun y hy => (fit y).mpr (le y hy))
  have pw := PositionWalk.pairwise rel add r
  rw [← e,List.pairwise_map] at pw
  exact ⟨ps,e,pw⟩

theorem encode (fit : L ≤ t) {x z : ℕ × ↥Ty} {xs : List (ℕ × ↥Ty)}
    (r : PositionWalk.Route W z x xs) (le : ∀ y ∈ x :: xs, y.1 ≤ t-L) :
    ∃ ps : List ↥P, ps.map Subtype.val = x :: xs ∧ LiftChains.Chain G (ps.map R) ∧
      (∀ C ∈ ps.map R, L ≤ StableRemainder.remaining f t C) ∧
      (ps.map R).length = (x :: xs).length := by
  letI : Nonempty ↥Ty := inhabited_types f L b st
  obtain ⟨ps,e,pw⟩ := route_positions W (additive f L b hp st) P (fits f t L fit) r le
  have ch := (StableLinkOrder.chain_iff f T L b hp st ps).mp pw
  refine ⟨ps,e,ch,?_,?_⟩
  · intro C hc
    exact (stable_remaining f t L (ch.1 C hc)).mp (map_stable f T L b hp st ps C hc)
  · rw [← e,List.length_map,List.length_map]

def Attained (n : ℕ) : Prop :=
  ∃ cs, LiftChains.Chain G cs ∧ (∀ C ∈ cs, L ≤ StableRemainder.remaining f t C) ∧
    cs.length = n

include hp st in
theorem score_chain (fit : L ≤ t) {a : ↥Ty} {n : ℕ}
    (s : PositionWalk.Score W a (t-L) n) : Attained f t L n := by
  obtain ⟨x,xs,j,r,len,le⟩ := s
  obtain ⟨ps,_,ch,hs,size⟩ := encode f t L b hp st fit r le
  exact ⟨ps.map R,ch,hs,size.trans len⟩

/-! ## Decode with weak order, including ties -/

theorem route_of_pairs {Y : Type v} (rel : Y → Y → ℕ → Prop)
    {x : ℕ × Y} {xs : List (ℕ × Y)} (h : (x :: xs).Pairwise (PositionWalk.Step rel)) :
    ∃ z, PositionWalk.Route rel z x xs := by
  induction xs generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨z,r⟩ := ih tail
    exact ⟨z,head y List.mem_cons_self,r⟩

theorem score_positions {Y : Type v} (rel : Y → Y → ℕ → Prop)
    (S : Set (ℕ × Y)) {m : ℕ} (fit : ∀ x, x ∈ S ↔ x.1 ≤ m)
    {ps : List ↥S} (ne : ps ≠ [])
    (pw : ps.Pairwise (fun a d => PositionWalk.Step rel a.val d.val)) :
    ∃ a, PositionWalk.Score rel a m ps.length := by
  have facts : (ps.map Subtype.val).Pairwise (PositionWalk.Step rel) :=
    List.pairwise_map.mpr pw
  have inside : ∀ x ∈ ps.map Subtype.val, x.1 ≤ m := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact (fit p.val).mp p.property
  have len : (ps.map Subtype.val).length = ps.length := List.length_map _
  rw [← len]
  cases ps with
  | nil => exact (ne rfl).elim
  | cons x xs =>
    rw [List.map_cons] at facts
    obtain ⟨⟨j,a⟩,r⟩ := route_of_pairs rel facts
    exact ⟨a,x.val,xs.map Subtype.val,j,r,rfl,inside⟩

include hp st in
theorem chain_score (fit : L ≤ t) {cs : List (Set V)}
    (ch : LiftChains.Chain G cs) (hs : ∀ C ∈ cs, L ≤ StableRemainder.remaining f t C)
    (ne : cs ≠ []) : ∃ a, PositionWalk.Score W a (t-L) cs.length := by
  have stable_cs := fun C hc => (stable_remaining f t L (ch.1 C hc)).mpr (hs C hc)
  obtain ⟨ps,⟨pw,eq,len⟩,_⟩ := recover f T L b hp st ch stable_cs
  have nonempty : ps ≠ [] := by
    intro empty
    subst ps
    exact ne eq.symm
  rw [← len]
  exact score_positions W P (fits f t L fit) nonempty pw

include hp st in
theorem lengths (fit : L ≤ t) (n : ℕ) :
    Attained f t L n ↔ n = 0 ∨ ∃ a, PositionWalk.Score W a (t-L) n := by
  constructor
  · rintro ⟨cs,ch,hs,rfl⟩
    by_cases e : cs = []
    · exact Or.inl (by rw [e]; rfl)
    · exact Or.inr (chain_score f t L b hp st fit ch hs e)
  · rintro (rfl | ⟨a,h⟩)
    · exact ⟨[],LiftChains.nil_chain G,by simp,rfl⟩
    · exact score_chain f t L b hp st fit h

/-! ## Comparing attained maxima -/

theorem maximum_of_lengths {Y : Type v} [Fintype Y] [Nonempty Y]
    (rel : Y → Y → ℕ → Prop) (zero : PositionWalk.StrictZero rel)
    (law : ∀ n, Attained f t L n ↔ n = 0 ∨ ∃ a, PositionWalk.Score rel a (t-L) n) :
    StableRemainder.M f t L = BudgetWalk.B (PositionWalk.cost rel) (t-L) := by
  obtain ⟨⟨cs,ch,hs,len,_⟩,upper,_⟩ := StableRemainder.stable_max f t L
  obtain ⟨best,bound⟩ := PositionWalk.maximum rel zero (t-L)
  apply le_antisymm
  · have att : Attained f t L (StableRemainder.M f t L) := ⟨cs,ch,hs,len⟩
    rcases (law _).mp att with e | ⟨a,score⟩
    · rw [e]; exact Nat.zero_le _
    · exact bound a _ score
  · obtain ⟨ds,chain,stable_ds,size⟩ := (law _).mpr (Or.inr best)
    exact size.symm.le.trans (upper ds chain stable_ds)

include hp st in
theorem maximum_eq (fit : L ≤ t) :
    StableRemainder.M f t L = BudgetWalk.B (PositionWalk.cost W) (t-L) := by
  letI : Nonempty ↥Ty := inhabited_types f L b st
  exact maximum_of_lengths f t L W (strict_zero f L b hp st) (lengths f t L b hp st fit)

include hp st in
theorem height_bounds (fit : L ≤ t) :
    BudgetWalk.B (PositionWalk.cost W) (t-L) ≤ ChainRate.H f t ∧
    ChainRate.H f t ≤ BudgetWalk.B (PositionWalk.cost W) (t-L) + StableRemainder.K f L :=
  StableRemainder.budget_bounds f t hp L st.1.1 fit (BudgetWalk.B (PositionWalk.cost W))
    (maximum_eq f t L b hp st fit).symm

include hp st in
theorem boundary :
    StableRemainder.M f L L = BudgetWalk.B (PositionWalk.cost W) 0 ∧
    BudgetWalk.B (PositionWalk.cost W) 0 ≤ ChainRate.H f L ∧
    ChainRate.H f L ≤ BudgetWalk.B (PositionWalk.cost W) 0 + StableRemainder.K f L := by
  simpa only [Nat.sub_self] using And.intro (maximum_eq f L L b hp st le_rfl)
    (height_bounds f L L b hp st le_rfl)

/-! ## Threshold-independent inputs

The following interface speaks only of fitting positions, stable critical
classes and strict reach. It has no count sequence or leastness field.
-/

def Presents {Z : Type v} (edge : Z → Z → ℕ → Prop) (coords : Set (ℕ × Z))
    (choose : ↥coords → Set V) : Prop :=
  (∀ x : ℕ × Z, x ∈ coords ↔ x.1 ≤ t-L) ∧
  (∀ p, Critical G (choose p) ∧ L ≤ StableRemainder.remaining f t (choose p)) ∧
  (∀ C, Critical G C → L ≤ StableRemainder.remaining f t C → ∃ p, choose p = C) ∧
  ∀ p q : ↥coords, PositionWalk.Step edge p.val q.val ↔
    choose p ≠ choose q ∧ (G).reaches (choose p) (choose q)

theorem presentation_order {Y : Type v}
    (rel : Y → Y → ℕ → Prop) (S : Set (ℕ × Y)) (pick : ↥S → Set V)
    (h : P2A.StableBudget.Presents f t L rel S pick) (ps : List ↥S) :
    ps.Pairwise (fun a d => PositionWalk.Step rel a.val d.val) ↔
      LiftChains.Chain G (ps.map pick) := by
  induction ps with
  | nil => exact ⟨fun _ => LiftChains.nil_chain G,fun _ => .nil⟩
  | cons p ps ih =>
    rw [List.pairwise_cons,List.map_cons,LiftChains.chain_cons,← ih]
    constructor
    · rintro ⟨head,tail⟩
      refine ⟨(h.2.1 p).1,?_,?_,tail⟩
      · intro mem
        obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
        exact ((h.2.2.2 p q).mp (head q hq)).1 eq.symm
      · intro C mem
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
        exact ((h.2.2.2 p q).mp (head q hq)).2
    · rintro ⟨_,ne,all,tail⟩
      refine ⟨?_,tail⟩
      intro q hq
      have mem := List.mem_map_of_mem (f := pick) hq
      exact (h.2.2.2 p q).mpr ⟨fun eq => ne (eq.symm ▸ mem),all _ mem⟩

theorem presentation_cover {Y : Type v}
    (rel : Y → Y → ℕ → Prop) (S : Set (ℕ × Y)) (pick : ↥S → Set V)
    (h : P2A.StableBudget.Presents f t L rel S pick) {cs : List (Set V)}
    (ch : LiftChains.Chain G cs) (hs : ∀ C ∈ cs, L ≤ StableRemainder.remaining f t C) :
    ∃ ps : List ↥S, ps.map pick = cs := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons C cs ih =>
    obtain ⟨p,eq⟩ := h.2.2.1 C (ch.1 C List.mem_cons_self) (hs C List.mem_cons_self)
    obtain ⟨ps,tail⟩ := ih (LiftChains.chain_cons.mp ch).2.2.2
      (fun D hd => hs D (List.mem_cons_of_mem _ hd))
    exact ⟨p :: ps,congrArg₂ List.cons eq tail⟩

theorem presentation_lengths {Y : Type v} [Fintype Y] [Nonempty Y]
    (rel : Y → Y → ℕ → Prop) (S : Set (ℕ × Y)) (pick : ↥S → Set V)
    (h : P2A.StableBudget.Presents f t L rel S pick)
    (add : PositionWalk.Adds rel) (n : ℕ) :
    Attained f t L n ↔ n = 0 ∨ ∃ a, PositionWalk.Score rel a (t-L) n := by
  constructor
  · rintro ⟨cs,ch,hs,rfl⟩
    obtain ⟨ps,rfl⟩ := presentation_cover f t L rel S pick h ch hs
    rw [List.length_map]
    by_cases empty : ps = []
    · exact Or.inl (by rw [empty]; rfl)
    · have pw := (presentation_order f t L rel S pick h ps).mpr ch
      exact Or.inr (score_positions rel S h.1 empty pw)
  · rintro (rfl | ⟨a,x,xs,j,r,len,le⟩)
    · exact ⟨[],LiftChains.nil_chain G,by simp,rfl⟩
    · obtain ⟨ps,eq,pw⟩ := route_positions rel add S h.1 r le
      refine ⟨ps.map pick,(presentation_order f t L rel S pick h ps).mp pw,?_,?_⟩
      · intro C mem
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
        exact (h.2.1 p).2
      · rw [← eq,List.length_map] at len
        exact (List.length_map pick).trans len

include hp in
theorem of_presentation {Y : Type v} [Fintype Y] [Nonempty Y]
    (rel : Y → Y → ℕ → Prop) (S : Set (ℕ × Y)) (pick : ↥S → Set V)
    (hl : 1 ≤ L) (fit : L ≤ t) (h : P2A.StableBudget.Presents f t L rel S pick)
    (zero : PositionWalk.StrictZero rel) (add : PositionWalk.Adds rel) :
    StableRemainder.M f t L = BudgetWalk.B (PositionWalk.cost rel) (t-L) ∧
    BudgetWalk.B (PositionWalk.cost rel) (t-L) ≤ ChainRate.H f t ∧
    ChainRate.H f t ≤ BudgetWalk.B (PositionWalk.cost rel) (t-L) + StableRemainder.K f L := by
  have eq := maximum_of_lengths f t L rel zero (presentation_lengths f t L rel S pick h add)
  exact ⟨eq,StableRemainder.budget_bounds f t hp L hl fit (BudgetWalk.B (PositionWalk.cost rel))
    eq.symm⟩

/-- The current certificate supplies every representative field. -/
theorem actual_presentation (fit : L ≤ t) : P2A.StableBudget.Presents f t L W P R := by
  refine ⟨fits f t L fit,?_,?_,?_⟩
  · intro p
    have h := (names_layer f T L (rep_names f T L b hp st p)).2
    exact ⟨h.1,(stable_remaining f t L h.1).mp h⟩
  · intro C hc le
    obtain ⟨p,named,_⟩ := name_unique f T L b hp st ((stable_remaining f t L hc).mpr le)
    exact ⟨p,(rep_iff f T L b hp st p C).mpr named⟩
  · intro p q
    exact (before_step f t L p q).symm.trans (StableLinkOrder.before_iff f T L b hp st p q)

end P2A.StableBudget
