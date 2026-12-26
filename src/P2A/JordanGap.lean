import P2A.JordanHeight
import P2A.StableCycle

/-! # Jordan height and critical gaps

Use the literal complex shifted operator for the index. At depth zero use
the separate convention. All horizon selectors below are derived from
class counts, with no coherence hypothesis on a chosen family.
-/

namespace P2A.JordanGap
open P2A.Core P2A.Cascade P2A.CriticalLift P2A.IntervalLift P2A.CyclicLayer
open P2A.CriticalSequence (c)
open P2A.ChainRate (H)
open P2A.SingleGap (selector Gap)
open P2A.GapMaximum (stackLink)
open P2A.StableRemainder (M K)
open P2A.StableCycle (Flat Small)
open P2A.RingTrace (collisionSeq)
open Filter Asymptotics
open scoped Topology
attribute [local instance] P2A.IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (hp : 0 < CriticalSequence.R f)

noncomputable def height (t : ℕ) : ℕ :=
  if ht : 0 < t then
    JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht))
  else 0

theorem zero : height f 0 = 0 := by simp [height]

theorem literal (t : ℕ) (ht : 0 < t) :
    height f t = JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht)) := by
  rw [height,dif_pos ht]

theorem reference (t : ℕ) (ht : 0 < t) :
    rho (Iterate.Q f ⟨t⟩ ht) = CriticalSequence.R f :=
  RingGrowth.rho_eq_one f ⟨t⟩ ht

include hp in
theorem actual (t : ℕ) : height f t = H f t := by
  by_cases ht : 0 < t
  · exact (literal f t ht).trans (JordanHeight.actual f hp ⟨t⟩ ht).1
  · have e : t = 0 := by omega
    subst t
    exact (zero f).trans (ChainRate.at_zero f).symm

include hp in
theorem function_eq : height f = H f := funext (actual f hp)

include hp in
theorem stack (t : ℕ) (ht : 0 < t) :
    height f t = LiftChains.maximum (machine f ⟨t⟩).pairGraph :=
  (actual f hp t).trans (ChainRate.at_pos f t ht)

include hp in
theorem literal_max (t : ℕ) (ht : 0 < t) :
    height f t = LiftChains.maximum (Iterate.Q f ⟨t⟩ ht) :=
  (actual f hp t).trans (JordanHeight.actual f hp ⟨t⟩ ht).2.symm

include hp in
theorem literal_chain (t : ℕ) (ht : 0 < t) :
    LiftChains.Attains (Iterate.Q f ⟨t⟩ ht) (height f t) := by
  rw [literal_max f hp t ht]
  exact LiftChains.maximum_attained _

theorem witness (t : ℕ) (ht : 0 < t) (n : ℕ) :
    n < height f t ↔ ∃ x,
      (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht) ^ (n+1)) x = 0 ∧
      (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht) ^ n) x ≠ 0 := by
  rw [literal f t ht]
  exact JordanHeight.longest _ n

include hp in
theorem rate :
    Tendsto (fun n : ℕ => (height f n : ℝ)/n) atTop
      (𝓝 (sInf ((fun n : ℕ => (height f n : ℝ)/n) '' Set.Ici 1))) := by
  rw [function_eq f hp]
  exact ChainRate.rate f hp

/-! ## A. One class per layer determines the family -/

def Layers (T : ℕ) : Prop :=
  ∀ d : Depth, d.val ≤ T → ∀ j : Layer d, StableCounts.stackCount f d j = 1

def LiteralLayers (T : ℕ) : Prop :=
  ∀ (d : Depth) (hd : 0 < d.val), d.val ≤ T → ∀ j : Layer d,
    StableCounts.literalCount f d hd j = 1

def Counts (T : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ T → c f j = 1

variable (T : ℕ)

include hp in
theorem diagonal_iff : Layers f T ↔ Counts f T := by
  constructor
  · intro layers j hj fit
    exact (StableCounts.diagonal f hp j hj).symm.trans (layers ⟨j⟩ fit ⟨j,hj,le_rfl⟩)
  · intro counts d fit j
    have pos := (show 1 ≤ j.val from j.pos).trans j.le
    exact (ConvexClient.counts f hp d pos j).1.trans
      (counts j.val j.pos (j.le.trans fit))

include hp in
theorem literal_iff : LiteralLayers f T ↔ Layers f T := by
  constructor
  · intro h d fit j
    have pos := (show 1 ≤ j.val from j.pos).trans j.le
    have eq := ConvexClient.counts f hp d pos j
    exact eq.1.trans (eq.2.1.symm.trans (h d pos fit j))
  · intro h d pos fit j
    have eq := ConvexClient.counts f hp d pos j
    exact eq.2.1.trans (eq.1.symm.trans (h d fit j))

theorem restrict {S : ℕ} (layers : Layers f T) (fit : S ≤ T) : Layers f S :=
  fun d le => layers d (le.trans fit)

def Row (d i : ℕ) (D : Set (Pair (Stack f ⟨d⟩))) : Prop :=
  Critical (machine f ⟨d⟩).pairGraph D ∧
    ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i

variable (layers : Layers f T)

include layers in
theorem unique_row (d : ℕ) (fit : d ≤ T) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ d) :
    ∃! D, Row f d i D := by
  classical
  let j : Layer ⟨d⟩ := ⟨d-i+1, by omega, by change d-i+1 ≤ d; omega⟩
  have card := layers ⟨d⟩ fit j
  unfold StableCounts.stackCount at card
  obtain ⟨S,uniq⟩ := Fintype.card_eq_one_iff.mp card
  refine ⟨S.val,?_,?_⟩
  · obtain ⟨x,hx⟩ := LiftReach.scc_nonempty S.property.1.1
    refine ⟨S.property.1,x,hx,?_⟩
    have eq := S.property.2 x hx
    change d - (first f ⟨d⟩ x).val = d-i+1 at eq
    omega
  · rintro D ⟨crit,x,hx,eq⟩
    have same : ComponentSum.AtLevel (fun q => (layer f ⟨d⟩ q).val) j.val D := by
      intro y hy
      change (layer f ⟨d⟩ y).val = j.val
      rw [layer_component f ⟨d⟩ crit.1 hy hx]
      change d - (first f ⟨d⟩ x).val = d-i+1
      omega
    exact congrArg Subtype.val (uniq ⟨D,crit,same⟩)

include layers in
theorem selected_row (d : ℕ) (fit : d ≤ T) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ d) :
    Row f d i (selector f d i) := by
  have ex := (unique_row f T layers d fit i lo hi).exists
  unfold selector
  unfold Row at ex
  rw [dif_pos ex]
  exact ex.choose_spec

include layers in
theorem rows : ∀ d : ℕ, 1 ≤ d → d ≤ T → ∀ i : ℕ, 1 ≤ i → i ≤ d →
    ∀ D, (Critical (machine f ⟨d⟩).pairGraph D ∧
      ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i) ↔ D = selector f d i := by
  intro d _ fit i lo hi D
  have chosen := selected_row f T layers d fit i lo hi
  exact ⟨fun h => (unique_row f T layers d fit i lo hi).unique h chosen,
    fun eq => eq.symm ▸ chosen⟩

include hp layers in
theorem over (t s : Depth) (a : ℕ) (fit : a+s.val ≤ t.val) (le : t.val ≤ T)
    (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ s.val) (D : Set (kept f t s a fit)) :
    CriticalOver (lift f t s a fit) D (selector f s.val k) ↔
      D = Subtype.val ⁻¹' selector f t.val (a+k) :=
  GapTransport.selected f (selector f) T hp (rows f T layers) t s a fit le k lo hi D

include hp layers in
theorem projection (t s : Depth) (a : ℕ) (fit : a+s.val ≤ t.val) (le : t.val ≤ T)
    (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ s.val) :
    (lift f t s a fit).vertex '' (Subtype.val ⁻¹' selector f t.val (a+k)) =
      selector f s.val k := by
  have hc := (selected_row f T layers s.val (by omega) k lo hi).1
  have above := (over f hp T layers t s a fit le k lo hi _).mpr rfl
  exact (onto_closed (lift f t s a fit) hc above).1

include hp layers in
theorem interval (t s : Depth) (a : ℕ) (fit : a+s.val ≤ t.val) (le : t.val ≤ T)
    (k l : ℕ) (hk : 1 ≤ k) (ks : k ≤ s.val) (hl : 1 ≤ l) (ls : l ≤ s.val) :
    stackLink f (selector f) t.val (a+k) (a+l) ↔ stackLink f (selector f) s.val k l :=
  GapTransport.interval_link f (selector f) T hp (rows f T layers) t s a fit le k l hk ks hl ls

open scoped Classical

/-! ## B. A horizon uses only the gaps seen inside it -/

local notation "links" => (stackLink f (selector f))
local notation "gaps" => (GapLaw.gaps links T)

include hp layers in
theorem gap_law :
    (∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ d → d ≤ T →
      (links d i j ↔ j-i ∈ gaps)) ∧
    (∀ a ∈ gaps, ∀ b ∈ gaps, a+b < T → a+b ∈ gaps) :=
  GapTransport.gap_law f (selector f) T hp (rows f T layers)

include hp layers in
theorem place (d i g : ℕ) (lo : 1 ≤ i) (pos : 0 < g) (fit : i+g ≤ d) (le : d ≤ T) :
    links d i (i+g) ↔ Gap f g := by
  rw [(gap_law f hp T layers).1 d i (i+g) lo (by omega) fit le,
    Nat.add_sub_cancel_left,SingleGap.truncation]
  exact and_iff_right (by omega)

include hp layers in
theorem add (a b : ℕ) (ha : Gap f a) (hb : Gap f b) (fit : a+b < T) :
    Gap f (a+b) := by
  have ma := (SingleGap.truncation f T a).mpr ⟨by omega,ha⟩
  have mb := (SingleGap.truncation f T b).mpr ⟨by omega,hb⟩
  exact ((SingleGap.truncation f T _).mp ((gap_law f hp T layers).2 a ma b mb fit)).2

noncomputable def visits (t : ℕ) : ℕ :=
  if h : (gaps).Nonempty then 1+(t-1)/(gaps).min' h else 1

include hp layers in
theorem attained (t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T) :
    height f t = visits f T t ∧
    (∀ cs, LiftChains.Chain (machine f ⟨t⟩).pairGraph cs → cs.length ≤ height f t) ∧
    ∃ cs, cs ≠ [] ∧ LiftChains.Chain (machine f ⟨t⟩).pairGraph cs ∧ cs.length = height f t := by
  obtain ⟨eq,upper,hit⟩ := GapTransport.attained f (selector f) T hp
    (rows f T layers) t ht fit
  have law : height f t = visits f T t := (stack f hp t ht).trans eq
  rw [law]
  exact ⟨rfl,upper,hit⟩

include hp layers in
theorem least (d : ℕ) (hd : Gap f d) (seen : d < T)
    (minimal : ∀ g, g < T → Gap f g → d ≤ g) (t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T) :
    height f t = 1+(t-1)/d := by
  have mem := (SingleGap.truncation f T d).mpr ⟨seen,hd⟩
  have ne : (gaps).Nonempty := ⟨d,mem⟩
  have h := (SingleGap.truncation f T _).mp (Finset.min'_mem gaps ne)
  have eq : (gaps).min' ne = d := le_antisymm (Finset.min'_le gaps d mem) (minimal _ h.1 h.2)
  rw [(attained f hp T layers t ht fit).1,visits,dif_pos ne,eq]

include hp layers in
theorem no_gap (none : ∀ g, g < T → ¬ Gap f g) (t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T) :
    height f t = 1 := by
  have empty : ¬ (gaps).Nonempty := by
    rintro ⟨g,mem⟩
    obtain ⟨le,hg⟩ := (SingleGap.truncation f T g).mp mem
    exact none g le hg
  rw [(attained f hp T layers t ht fit).1,visits,dif_neg empty]

def Horizon : Prop :=
  ((∀ g, g < T → ¬ Gap f g) ∧ ∀ t, 1 ≤ t → t ≤ T → height f t = 1) ∨
  ∃ d, 0 < d ∧ d < T ∧ Gap f d ∧ (∀ g, g < T → Gap f g → d ≤ g) ∧
    ∀ t, 1 ≤ t → t ≤ T → height f t = 1+(t-1)/d

include hp layers in
theorem horizon : Horizon f T := by
  by_cases ex : ∃ d, d < T ∧ Gap f d
  · let d := Nat.find ex
    obtain ⟨seen,hd⟩ := Nat.find_spec ex
    have minimal : ∀ g, g < T → Gap f g → d ≤ g :=
      fun _ le hg => Nat.find_min' ex ⟨le,hg⟩
    exact Or.inr ⟨d,hd.1,seen,hd,minimal,least f hp T layers d hd seen minimal⟩
  · have no : ∀ g, g < T → ¬ Gap f g := fun g le h => ex ⟨g,le,h⟩
    exact Or.inl ⟨no,no_gap f hp T layers no⟩

include hp in
theorem literal_law (h : LiteralLayers f T) : Horizon f T :=
  horizon f hp T ((literal_iff f hp T).mp h)

include hp in
theorem at_one (h : Layers f 1) : height f 1 = 1 := by
  refine no_gap f hp 1 h ?_ 1 le_rfl le_rfl
  intro g lt hg
  exact (not_lt_of_ge hg.1) lt

/-! ## C. All depths, including genuine absence -/

def Global : Prop :=
  ((∀ g, ¬ Gap f g) ∧ ∀ t, 1 ≤ t → height f t = 1) ∨
  ∃ d, Gap f d ∧ (∀ g, Gap f g → d ≤ g) ∧
    (∀ t, 1 ≤ t → height f t = 1+(t-1)/d) ∧
    (∀ t, 1 ≤ t → t ≤ d → height f t = 1) ∧
    ∀ t, 1 ≤ t → height f (t+d) = height f t + 1

include hp in
theorem all_depths (all : ∀ N, Layers f N) : Global f := by
  by_cases ex : ∃ d, Gap f d
  · let d := Nat.find ex
    have hd : Gap f d := Nat.find_spec ex
    have minimal : ∀ g, Gap f g → d ≤ g := fun _ h => Nat.find_min' ex h
    have eq : ∀ t, 1 ≤ t → height f t = 1+(t-1)/d := by
      intro t ht
      let N := max t (d+1)
      exact least f hp N (all N) d hd (Nat.lt_of_succ_le (le_max_right t (d+1)))
        (fun g _ => minimal g) t ht (le_max_left _ _)
    refine Or.inr ⟨d,hd,minimal,eq,?_,?_⟩
    · intro t ht le
      rw [eq t ht,Nat.div_eq_of_lt (show t-1 < d by omega),Nat.add_zero]
    · intro t ht
      rw [eq (t+d) (by omega),eq t ht,show t+d-1 = t-1+d by omega,
        Nat.add_div_right _ hd.1,Nat.add_assoc]
  · have no := fun g (h : Gap f g) => ex ⟨g,h⟩
    exact Or.inl ⟨no,fun t ht => no_gap f hp t (all t) (fun g _ => no g) t ht le_rfl⟩

variable (one : c f 1 = 1) (small : Small f)

include hp one small in
theorem collision_layers (N : ℕ) : Layers f N :=
  (diagonal_iff f hp N).mpr (fun j hj _ => SingleGap.counts f hp one small j hj)

include hp one small in
theorem collision_law : Global f :=
  all_depths f hp (collision_layers f hp one small)

include hp in
theorem from_collision
    (single : StableCounts.literalCount f ⟨1⟩ (by decide) ⟨1,by decide,le_rfl⟩ = 1)
    (errors : ∀ j : ℕ, 1 ≤ j →
      (fun n : ℕ => (collisionSeq f ⟨j⟩ n : ℝ) - (j:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ))
        =o[atTop] (fun n => CriticalSequence.R f ^ n)) :
    Global f := by
  have cnt := (ConvexClient.counts f hp ⟨1⟩ (by decide) ⟨1,by decide,le_rfl⟩).2.1
  exact collision_law f hp (cnt.symm.trans single) errors

include hp one small in
theorem disjoint (no : ∀ g, ¬ Gap f g) :
    (∀ d i j, 1 ≤ i → i < j → j ≤ d → ¬ links d i j) ∧
    ∀ t, 1 ≤ t → height f t = 1 := by
  have all := collision_layers f hp one small
  refine ⟨?_,fun t ht => no_gap f hp t (all t) (fun g _ => no g) t ht le_rfl⟩
  intro d i j hi ij jd h
  have mem := (gap_law f hp d (all d)).1 d i j hi ij jd le_rfl |>.mp h
  exact no _ ((SingleGap.truncation f d _).mp mem).2

include hp one small in
theorem first_jump (d : ℕ) (hd : Gap f d) (minimal : ∀ g, Gap f g → d ≤ g) :
    height f d = 1 ∧ height f (d+1) = 2 := by
  have all := collision_layers f hp one small
  have eq := least f hp (d+1) (all (d+1)) d hd (Nat.lt_succ_self d)
    (fun g _ => minimal g)
  have pos := hd.1
  rw [eq d pos (by omega),eq (d+1) (by omega) le_rfl,
    Nat.div_eq_of_lt (show d-1 < d by omega),Nat.add_sub_cancel,Nat.div_self pos]
  exact ⟨rfl,rfl⟩

/-! ## D. The length-one budget at the literal index -/

local notation "Labels" => (StableTypes.family f (Depth.mk 1) 1)
local notation "cost₁" => (PositionWalk.cost (StableLinkOrder.link f 1))

include hp in
theorem exact_budget (flat : Flat f 1) (t : ℕ) (ht : 1 ≤ t) :
    M f t 1 = BudgetWalk.B cost₁ (t-1) ∧ height f t = BudgetWalk.B cost₁ (t-1) := by
  rw [actual f hp t]
  exact StableCycle.exact_budget f t hp flat ht

include hp small in
theorem collision_budget (t : ℕ) (ht : 1 ≤ t) :
    JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht)) =
      BudgetWalk.B cost₁ (t-1) :=
  (literal f t ht).symm.trans (exact_budget f hp (StableCycle.collision_flat f hp small) t ht).2

include hp one small in
theorem no_cost (a : ↥Labels) : cost₁ a a = none ↔ ∀ g, ¬ Gap f g := by
  rw [PositionWalk.absent]
  exact forall_congr' fun g => not_congr (StableCycle.gap_link f hp one small a g)

include hp one small in
theorem one_type (a : ↥Labels) :
    (cost₁ a a = none ∧ (∀ g, ¬ Gap f g) ∧ ∀ t, 1 ≤ t →
      height f t = 1 ∧ BudgetWalk.B cost₁ (t-1) = 1) ∨
    ∃ d, 0 < d ∧ cost₁ a a = some d ∧ Gap f d ∧ (∀ g, Gap f g → d ≤ g) ∧
      ∀ t, 1 ≤ t → height f t = 1+(t-1)/d ∧ BudgetWalk.B cost₁ (t-1) = 1+(t-1)/d ∧
        height f (t+d) = height f t + 1 := by
  rw [function_eq f hp]
  rcases StableCycle.one_type f hp one small a with ⟨h,eq⟩ | ⟨d,pos,h,eq⟩
  · exact Or.inl ⟨h,(no_cost f hp one small a).mp h,eq⟩
  · obtain ⟨gap,minimal⟩ := (StableCycle.gap_cost f hp one small a d).mp h
    exact Or.inr ⟨d,pos,h,gap,minimal,eq⟩

include hp one small in
theorem index_step (a : ↥Labels) (d : ℕ) (he : cost₁ a a = some d)
    (t : ℕ) (ht : 1 ≤ t) :
    JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t+d⟩ (show 0 < t+d by omega))) =
      JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht)) + 1 := by
  rw [← literal f (t+d) (by omega),← literal f t ht]
  rcases one_type f hp one small a with ⟨h,_⟩ | ⟨e,_,eq,_,_,law⟩
  · rw [he] at h
    cases h
  · have same := Option.some.inj (eq.symm.trans he)
    subst e
    exact (law t ht).2.2

include hp one small in
theorem label_exists : ∃ a : ↥Labels,
    (cost₁ a a = none ∧ ∀ t, 1 ≤ t → height f t = 1) ∨
      ∃ d, cost₁ a a = some d ∧ ∀ t, 1 ≤ t → height f t = 1+(t-1)/d := by
  obtain ⟨a⟩ := StableCycle.labels f 1 hp (by decide)
  refine ⟨a,?_⟩
  rcases one_type f hp one small a with ⟨h,_,eq⟩ | ⟨d,_,h,_,_,eq⟩
  · exact Or.inl ⟨h,fun t ht => (eq t ht).1⟩
  · exact Or.inr ⟨d,h,fun t ht => (eq t ht).1⟩

/-! ## E. Stable tails at any certified positive length -/

variable (L : ℕ) (hl : 0 < L) (flat : Flat f L)
local notation "Ty" => (StableTypes.family f (Depth.mk L) L)
local notation "costs" => (PositionWalk.cost (StableLinkOrder.link f L))

include hp hl flat in
theorem sandwich (t : ℕ) (fit : L ≤ t) :
    M f t L = BudgetWalk.B costs (t-L) ∧
    BudgetWalk.B costs (t-L) ≤ height f t ∧ height f t ≤ BudgetWalk.B costs (t-L) + K f L := by
  rw [actual f hp t]
  exact StableCycle.budget f t L hp hl flat fit

include hp hl flat in
theorem acyclic (no : ∀ a d r, ¬ CycleRemoval.Simple costs a d r) :
    ∃ m, L ≤ m ∧ ∀ t ≥ m, height f t = height f m := by
  rw [function_eq f hp]
  exact StableCycle.constant_height f L hp hl flat no

def Slope (p q : ℕ) : Prop :=
  0 < p ∧ p ≤ c f L ∧ 0 < q ∧ Nat.Coprime p q ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, |(height f t : ℝ) - ((p:ℝ)/q)*t| ≤ C) ∧
  Tendsto (fun t : ℕ => (height f t : ℝ)/t) atTop (𝓝 ((p:ℝ)/q)) ∧
  sInf ((fun t : ℕ => (height f t : ℝ)/t) '' Set.Ici 1) = (p:ℝ)/q

include hp hl flat in
theorem cyclic (has : ∃ a d r, CycleRemoval.Simple costs a d r) :
    ∃ (a : ↥Ty) (d r p q : ℕ), StableCycle.Selected f L a d r p q ∧
      Slope f L p q ∧ 0 < (d:ℝ)/r ∧ (p:ℝ)/q = 1/((d:ℝ)/r) ∧
      ∀ y w k, 0 < k → BudgetWalk.Walk costs y y w (k+1) → (d:ℝ)/r ≤ (w:ℝ)/k := by
  obtain ⟨a,d,r,p,q,sel,growth⟩ := StableCycle.cyclic f L hp hl flat has
  refine ⟨a,d,r,p,q,sel,?_,StableCycle.minimum_mean f L sel⟩
  obtain ⟨_,_,_,_,pos,num,den,cop,_⟩ := sel
  unfold Slope
  rw [function_eq f hp]
  exact ⟨pos,num,den,cop,StableCycle.error_bound f L hp den growth,growth.2,
    StableCycle.infimum f L hp growth⟩

include hp hl flat in
theorem alternatives :
    (∃ m, L ≤ m ∧ ∀ t ≥ m, height f t = height f m) ∨ ∃ p q, Slope f L p q := by
  by_cases has : ∃ a d r, CycleRemoval.Simple costs a d r
  · obtain ⟨_,_,_,p,q,_,s,_⟩ := cyclic f hp L hl flat has
    exact Or.inr ⟨p,q,s⟩
  · exact Or.inl (acyclic f hp L hl flat (fun a d r h => has ⟨a,d,r,h⟩))

include hp in
theorem bounded (cap : ∃ b, ∀ j, 1 ≤ j → c f j ≤ b) :
    ∃ j, 0 < j ∧ Flat f j ∧
      ((∃ m, j ≤ m ∧ ∀ t ≥ m, height f t = height f m) ∨ ∃ p q, Slope f j p q) := by
  obtain ⟨j,pos,h⟩ := StableCycle.from_cap f hp cap
  exact ⟨j,pos,h,alternatives f hp j pos h⟩

end P2A.JordanGap
