import P2A.StableBudget
import P2A.TailThreshold
import P2A.OptimalCycle
import P2A.EndpointRates
import P2A.SingleGap
import P2A.PowerCClosure

/-! # Stable budgets and cycle growth at any constant tail

The chosen length L need not be the first constant index. The label family,
link relation, cost table and representatives always use that same length.
All height statements refer to the stack graph's critical chains.
-/

namespace P2A.StableCycle
open P2A.Core P2A.Cascade P2A.CriticalLift P2A.StableLinkOrder
open P2A.CriticalSequence (c)
open P2A.ChainRate (H)
open P2A.StableRemainder (M K)
open P2A.RingTrace (collisionSeq)
open Filter Asymptotics
open scoped Classical Topology

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

def Flat (L : ℕ) : Prop := ∀ n, L ≤ n → c f n = c f L

variable (t L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L) (flat : Flat f L)

local notation "T" => (Depth.mk t)
local notation "V" => (Pair (Stack f T))
local notation "G" => (Machine.pairGraph (machine f T))
local notation "Ty" => (StableTypes.family f (Depth.mk L) L)
local notation "P" => (places f T L)
local notation "W" => (StableLinkOrder.link f L)
local notation "costs" => (PositionWalk.cost W)

include hp in
theorem from_cap (cap : ∃ b, ∀ j, 1 ≤ j → c f j ≤ b) :
    ∃ j, 0 < j ∧ Flat f j := by
  obtain ⟨j,b,h⟩ := StableCounts.stabilize (c f) (CriticalSequence.bounds f hp) cap
  have eq := h.2.2.1
  exact ⟨j,h.1,fun n le => (eq n le).trans (eq j le_rfl).symm⟩

include flat in
theorem later (j : ℕ) (hj : L ≤ j) : Flat f j :=
  fun n hn => (flat n (hj.trans hn)).trans (flat j hj).symm

include hp hl in
theorem cardinality : Fintype.card ↥Ty = c f L := by
  have eq := StableCounts.diagonal f hp L hl
  unfold StableCounts.stackCount at eq
  rw [← Nat.card_eq_fintype_card] at eq ⊢
  exact eq

include hp hl in
theorem labels : Nonempty ↥Ty := by
  apply Fintype.card_pos_iff.mp
  rw [cardinality f L hp hl]
  exact (CriticalSequence.bounds f hp L hl).1

include hp hl flat in
theorem unique_class (p : ↥P) : ∃! C, Names f T L p C :=
  TailThreshold.type_unique f T L hp hl flat p.val.1 p.property p.val.2

noncomputable def representative (p : ↥P) : Set V :=
  Classical.choose (unique_class f t L hp hl flat p).exists

local notation "R" => (representative f t L hp hl flat)

theorem named (p : ↥P) : Names f T L p (R p) :=
  Classical.choose_spec (unique_class f t L hp hl flat p).exists

theorem exact_name (p : ↥P) (C : Set V) : R p = C ↔ Names f T L p C :=
  ⟨fun eq => eq ▸ named f t L hp hl flat p,
    fun h => (unique_class f t L hp hl flat p).unique (named f t L hp hl flat p) h⟩

/-- Coverage uses projection to L rows starting at the actual first difference. -/
theorem cover {C : Set V} (good : C ∈ stable f T L) : ∃ p, R p = C := by
  obtain ⟨j,le,fam⟩ := (stable_iff f T L C).mp good
  let i := t-j.val
  have bound : j.val ≤ t := j.le
  have fit : i+L ≤ t := by dsimp [i]; omega
  have row : TypeLinks.AtRow f T i C := (layer_offset f T j C).mp fam
  let D := TypeLinks.project f T ⟨L⟩ i fit C
  have top : TypeLinks.AtRow f ⟨L⟩ 0 D :=
    (TypeLinks.project_row f T ⟨L⟩ i fit hp 0 hl row).1
  have topType : D ∈ Ty := by
    refine ⟨top.1,?_⟩
    intro x hx
    change L - (CyclicLayer.first f ⟨L⟩ x).val = L
    rw [top.2 x hx,Nat.sub_zero]
  let p : ↥P := ⟨(i,⟨D,topType⟩),fit⟩
  exact ⟨p,(exact_name f t L hp hl flat p C).mpr ⟨row,rfl⟩⟩

include hp hl flat in
theorem placed_order {i j : ℕ} {p : i+L ≤ t} {q : j+L ≤ t}
    {a d : ↥Ty} {C D : Set V} (hc : TypeLinks.Typed f T L i p a C)
    (hd : TypeLinks.Typed f T L j q d D) (le : i ≤ j) :
    W a d (j-i) ↔ Strict f T C D := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left]
  have fit : i+(L+g) ≤ t := by omega
  exact (TailThreshold.links f T i L hp hl g fit a d).symm.trans
    (TailThreshold.specified f T i L hp hl flat g fit a d hc hd)

theorem order (p q : ↥P) :
    PositionWalk.Step W p.val q.val ↔ Strict f T (R p) (R q) := by
  have src := named f t L hp hl flat p
  have dst := named f t L hp hl flat q
  constructor
  · rintro ⟨le,h⟩
    exact (placed_order f t L hp hl flat src dst le).mp h
  · intro h
    have le := offset_le f T src.1 dst.1 h.2
    exact ⟨le,(placed_order f t L hp hl flat src dst le).mpr h⟩

theorem presents (fit : L ≤ t) : StableBudget.Presents f t L W P R := by
  refine ⟨StableBudget.fits f t L fit,?_,?_,order f t L hp hl flat⟩
  · intro p
    have stableP := (names_layer f T L (named f t L hp hl flat p)).2
    exact ⟨stableP.1,(StableBudget.stable_remaining f t L stableP.1).mp stableP⟩
  · intro C hc h
    exact cover f t L hp hl flat ((StableBudget.stable_remaining f t L hc).mpr h)

/-! ## A. Link laws and the stable budget -/

include hp hl flat in
theorem adds : PositionWalk.Adds W := by
  intro a d e g k ad de
  let n := L + (g+k)
  let S := places f ⟨n⟩ L
  let p : ↥S := ⟨(0,a),show 0+L ≤ n by dsimp [n]; omega⟩
  let q : ↥S := ⟨(g,d),show g+L ≤ n by dsimp [n]; omega⟩
  let r : ↥S := ⟨(g+k,e),show g+k+L ≤ n by dsimp [n]; omega⟩
  have pq : PositionWalk.Step W p.val q.val := ⟨Nat.zero_le g,ad⟩
  have qr : PositionWalk.Step W q.val r.val := by
    refine ⟨Nat.le_add_right g k,?_⟩
    change W d e (g+k-g)
    rwa [Nat.add_sub_cancel_left]
  have ord := order f n L hp hl flat
  have info := named f n L hp hl flat
  have pr := strict_trans f ⟨n⟩ (info p).1.1.1 (info q).1.1.1
    ((ord p q).mp pq) ((ord q r).mp qr)
  exact ((ord p r).mpr pr).2

include hp hl flat in
theorem strict : PositionWalk.StrictZero W := by
  refine ⟨?_,fun a d e => adds f L hp hl flat a d e 0 0⟩
  intro a loop
  let p : ↥(places f ⟨L⟩ L) := ⟨(0,a),(Nat.zero_add L).le⟩
  have bad := (order f L L hp hl flat p p).mp ⟨le_rfl,loop⟩
  exact bad.1 rfl

theorem ranked : BudgetWalk.Ranked costs (PositionWalk.rank W (strict f L hp hl flat)) :=
  PositionWalk.ranked W (strict f L hp hl flat)

include hp hl flat in
theorem budget (fit : L ≤ t) :
    M f t L = BudgetWalk.B costs (t-L) ∧
    BudgetWalk.B costs (t-L) ≤ H f t ∧ H f t ≤ BudgetWalk.B costs (t-L) + K f L := by
  letI : Nonempty ↥Ty := labels f L hp hl
  exact StableBudget.of_presentation f t L hp W P R hl fit (presents f t L hp hl flat fit)
    (strict f L hp hl flat) (adds f L hp hl flat)

include hp hl flat in
theorem later_budget (j : ℕ) (hj : L ≤ j) (fit : j ≤ t) :
    M f t j = BudgetWalk.B (PositionWalk.cost (link f j)) (t-j) ∧
    BudgetWalk.B (PositionWalk.cost (link f j)) (t-j) ≤ H f t ∧
    H f t ≤ BudgetWalk.B (PositionWalk.cost (link f j)) (t-j) + K f j :=
  budget f t j hp (hl.trans_le hj) (later f L flat j hj) fit

/-! ## B. Without a simple cycle, the whole height stabilizes -/

include hp hl flat in
theorem bounded_height (acyc : ∀ z d r, ¬ CycleRemoval.Simple costs z d r) (n : ℕ) :
    H f n ≤ c f L + K f L := by
  letI : Nonempty ↥Ty := labels f L hp hl
  have h := (budget f (max L n) L hp hl flat (le_max_left L n)).2.2
  have cap := CycleRemoval.acyclic_B costs _ (ranked f L hp hl flat) acyc (max L n-L)
  rw [cardinality f L hp hl] at cap
  exact (ChainRate.monotone f hp (le_max_right L n)).trans
    (h.trans (Nat.add_le_add_right cap _))

include hp hl flat in
theorem constant_height (acyc : ∀ z d r, ¬ CycleRemoval.Simple costs z d r) :
    ∃ m, L ≤ m ∧ ∀ n ≥ m, H f n = H f m := by
  letI : Nonempty ↥Ty := labels f L hp hl
  obtain ⟨m,eq⟩ := CycleRemoval.stabilizes costs _ (ranked f L hp hl flat) acyc
    (H f) (ChainRate.monotone f hp) L (K f L)
    ⟨L,fun n hn => (budget f n L hp hl flat hn).2.2⟩
  exact ⟨max L m,le_max_left _ _,fun n hn =>
    (eq n ((le_max_right L m).trans hn)).trans (eq _ (le_max_right L m)).symm⟩

/-! ## C. A single optimal cycle controls height and the limiting rate -/

/-- The selected cycle has weight d and r edges. Its reciprocal mean is p/q. -/
def Selected (z : ↥Ty) (d r p q : ℕ) : Prop :=
  CycleRemoval.Simple costs z d r ∧ 0 < r ∧ 0 < d ∧
  (∀ a w k, CycleRemoval.Simple costs a w k → d*k ≤ r*w) ∧
  0 < p ∧ p ≤ c f L ∧ 0 < q ∧ Nat.Coprime p q ∧ q*r = p*d ∧
  ∀ a w k, BudgetWalk.Walk costs a a w (k+1) → q*k ≤ p*w

def Growth (d p q : ℕ) : Prop :=
  (∀ n ≥ L, |(q:ℝ) * H f n - (p:ℝ)*n| ≤
    max ((p:ℝ)*((L:ℝ)+d)) ((q:ℝ)*((c f L : ℝ)+K f L))) ∧
  Tendsto (fun n : ℕ => (H f n : ℝ)/n) atTop (𝓝 ((p:ℝ)/q))

include hp hl flat in
theorem cyclic (has : ∃ z d r, CycleRemoval.Simple costs z d r) :
    ∃ z d r p q, Selected f L z d r p q ∧ Growth f L d p q := by
  letI : Nonempty ↥Ty := labels f L hp hl
  obtain ⟨z,d,r,p,q,cyc,pr,pd,best,pp,num,pq,cop,eq,closed,_,transfer⟩ :=
    OptimalCycle.cyclic costs _ (ranked f L hp hl flat) has
  obtain ⟨err,lim⟩ := transfer (H f) L (K f L)
    (fun n hn => (budget f n L hp hl flat hn).2)
  rw [cardinality f L hp hl] at num err
  exact ⟨z,d,r,p,q,⟨cyc,pr,pd,best,pp,num,pq,cop,eq,closed⟩,err,lim⟩

theorem minimum_mean {z : ↥Ty} {d r p q : ℕ} (sel : Selected f L z d r p q) :
    0 < (d:ℝ)/r ∧ (p:ℝ)/q = 1/((d:ℝ)/r) ∧
    ∀ a w k, 0 < k → BudgetWalk.Walk costs a a w (k+1) → (d:ℝ)/r ≤ (w:ℝ)/k := by
  obtain ⟨_,pr,pd,_,_,_,pq,_,eq,closed⟩ := sel
  have hr : 0 < (r:ℝ) := by exact_mod_cast pr
  have hd : 0 < (d:ℝ) := by exact_mod_cast pd
  have hq : 0 < (q:ℝ) := by exact_mod_cast pq
  have ratio : (q:ℝ)*r = (p:ℝ)*d := by exact_mod_cast eq
  refine ⟨div_pos hd hr,?_,?_⟩
  · rw [one_div,inv_div]
    exact (div_eq_div_iff hq.ne' hd.ne').mpr (ratio.symm.trans (mul_comm _ _))
  · intro a w k pos walk
    have hk : 0 < (k:ℝ) := by exact_mod_cast pos
    have h : (q:ℝ)*k ≤ (p:ℝ)*w := by exact_mod_cast closed a w k walk
    apply (div_le_div_iff₀ hr hk).mpr
    apply le_of_mul_le_mul_left _ hq
    calc
      (q:ℝ)*(d*k) = d*((q:ℝ)*k) := by ring
      _ ≤ d*((p:ℝ)*w) := mul_le_mul_of_nonneg_left h hd.le
      _ = (p:ℝ)*d*w := by ring
      _ = (q:ℝ)*(w*r) := by rw [← ratio]; ring

include hp in
theorem all_depths {d p q : ℕ} (growth : Growth f L d p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(q:ℝ)*H f n - (p:ℝ)*n| ≤ C := by
  let tailBound := max ((p:ℝ)*((L:ℝ)+d)) ((q:ℝ)*((c f L : ℝ)+K f L))
  let initial := (q:ℝ)*H f L + (p:ℝ)*L
  have pos : 0 ≤ initial := by unfold initial; positivity
  refine ⟨max initial tailBound,pos.trans (le_max_left _ _),?_⟩
  intro n
  by_cases late : L ≤ n
  · exact (growth.1 n late).trans (le_max_right _ _)
  · have le : n ≤ L := by omega
    have top : (q:ℝ)*H f n ≤ (q:ℝ)*H f L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ChainRate.monotone f hp le) (by positivity)
    have bot : (p:ℝ)*n ≤ (p:ℝ)*L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity)
    apply le_trans _ (le_max_left initial tailBound)
    unfold initial
    have pos1 : 0 ≤ (q:ℝ)*H f n := by positivity
    have pos2 : 0 ≤ (p:ℝ)*n := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩

include hp in
theorem infimum {d p q : ℕ} (growth : Growth f L d p q) :
    sInf ((fun n : ℕ => (H f n : ℝ)/n) '' Set.Ici 1) = (p:ℝ)/q :=
  tendsto_nhds_unique (ChainRate.rate f hp) growth.2

include hp in
theorem error_bound {d p q : ℕ} (hq : 0 < q) (growth : Growth f L d p q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(H f n:ℝ) - ((p:ℝ)/q)*n| ≤ C := by
  obtain ⟨C,pos,h⟩ := all_depths f L hp growth
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  refine ⟨C/q,div_nonneg pos hq'.le,?_⟩
  intro n
  rw [show (H f n:ℝ) - ((p:ℝ)/q)*n = ((q:ℝ)*H f n - (p:ℝ)*n)/q by
    field_simp, abs_div,abs_of_pos hq']
  exact div_le_div_of_nonneg_right (h n) hq'.le

/-! ## D. Translate the actual endpoint budgets on the fast set -/

theorem endpoint_inputs {z : ↥Ty} {d r p q : ℕ} (sel : Selected f L z d r p q) :
    EndpointRates.Comparison costs p q ∧ EndpointRates.Attains costs p q z := by
  obtain ⟨cyc,_,pd,best,_,_,_,_,eq,_⟩ := sel
  refine ⟨?_,⟨d,r,cyc,eq⟩⟩
  intro a w k h
  have aux : d*(q*k) ≤ d*(p*w) := calc
    d*(q*k) = q*(d*k) := by ring
    _ ≤ q*(r*w) := Nat.mul_le_mul_left q (best a w k h)
    _ = (q*r)*w := by ring
    _ = d*(p*w) := by rw [eq]; ring
  exact Nat.le_of_mul_le_mul_left aux pd

include hp hl flat in
theorem endpoint_translation {z : ↥Ty} {d r p q : ℕ} (sel : Selected f L z d r p q) :
    z ∈ EndpointRates.fastSet costs p q ∧
    FastRecurrence.Translation (EndpointRates.fastSet costs p q) p q (BudgetWalk.Ba costs) := by
  obtain ⟨cmp,hit⟩ := endpoint_inputs f L sel
  obtain ⟨_,_,_,_,pp,_,pq,cop,_⟩ := sel
  exact ⟨EndpointRates.base_fast hit,
    EndpointRates.translation (ranked f L hp hl flat) pp pq cop cmp ⟨z,hit⟩⟩

def Alternatives : Prop :=
  ((∀ z d r, ¬ CycleRemoval.Simple costs z d r) ∧
    ∃ m, L ≤ m ∧ ∀ n ≥ m, H f n = H f m) ∨
  ∃ z d r p q, Selected f L z d r p q ∧ Growth f L d p q ∧
    z ∈ EndpointRates.fastSet costs p q ∧
    FastRecurrence.Translation (EndpointRates.fastSet costs p q) p q (BudgetWalk.Ba costs)

include hp hl flat in
theorem cases_at : Alternatives f L := by
  by_cases ex : ∃ z d r, CycleRemoval.Simple costs z d r
  · obtain ⟨z,d,r,p,q,sel,g⟩ := cyclic f L hp hl flat ex
    exact Or.inr ⟨z,d,r,p,q,sel,g,endpoint_translation f L hp hl flat sel⟩
  · have no : ∀ z d r, ¬ CycleRemoval.Simple costs z d r := fun z d r h => ex ⟨z,d,r,h⟩
    exact Or.inl ⟨no,constant_height f L hp hl flat no⟩

include hp in
theorem classification (cap : ∃ b, ∀ j, 1 ≤ j → c f j ≤ b) :
    ∃ j, 0 < j ∧ Flat f j ∧ Alternatives f j := by
  obtain ⟨j,pos,h⟩ := from_cap f hp cap
  exact ⟨j,pos,h,cases_at f j hp pos h⟩

/-! ## E. Collision hypotheses and the exact one-row budget -/

def Small : Prop := ∀ j : ℕ, 1 ≤ j →
  (fun n : ℕ => (collisionSeq f ⟨j⟩ n : ℝ) - (j : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ))
    =o[atTop] (fun n => CriticalSequence.R f ^ n)

def Cofinal : Prop := ∀ j : ℕ, ∃ p k : ℕ, 1 ≤ p ∧ 2 ≤ k ∧ j ≤ p*k ∧
  (fun n : ℕ => (collisionSeq f ⟨p*k⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ))
    =o[atTop] (fun n => CriticalSequence.R f ^ n)

include hp in
theorem through_samples (samples : Cofinal f) : Small f := by
  intro j hj
  obtain ⟨p,k,pos,hk,le,sm⟩ := samples j
  exact (PowerCClosure.sample_iff_through f hp pos hk rfl).mp sm j hj le

include hp in
theorem collision_flat (small : Small f) : Flat f 1 := by
  intro j hj
  let k := max 2 j
  have hk : 2 ≤ k := le_max_left _ _
  have sample := CollisionPeripheral.sampled f hp 1 k (by decide) hk (by
    rw [one_mul]
    exact small k (by omega))
  exact SampledMultiplicity.critical_counts f hp (p := 1) (by decide) hk
    rfl sample j hj (by rw [one_mul]; exact le_max_right _ _)

theorem empty_remainder : K f 1 = 0 := by simp [K]

local notation "U" => (StableTypes.family f (Depth.mk 1) 1)
local notation "cost₁" => (PositionWalk.cost (link f 1))

include hp in
theorem exact_budget (h : Flat f 1) (ht : 1 ≤ t) :
    M f t 1 = BudgetWalk.B cost₁ (t-1) ∧ H f t = BudgetWalk.B cost₁ (t-1) := by
  obtain ⟨m,lower,upper⟩ := budget f t 1 hp (by decide) h ht
  rw [empty_remainder,Nat.add_zero] at upper
  exact ⟨m,le_antisymm upper lower⟩

include hp in
theorem sampled_law (samples : Cofinal f) :
    Flat f 1 ∧ Alternatives f 1 ∧
    ∀ n, 1 ≤ n → H f n = BudgetWalk.B cost₁ (n-1) := by
  have h := collision_flat f hp (through_samples f hp samples)
  exact ⟨h,cases_at f 1 hp (by decide) h,fun n hn => (exact_budget f n hp h hn).2⟩

variable (one : c f 1 = 1) (small : Small f)

include hp one small in
theorem selected_row (i : ℕ) (fit : i+1 ≤ t) (a : ↥U) :
    representative f t 1 hp (by decide) (collision_flat f hp small) ⟨(i,a),fit⟩ =
      SingleGap.selector f t (i+1) := by
  have row := (named f t 1 hp (by decide) (collision_flat f hp small) ⟨(i,a),fit⟩).1
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty row.1.1
  exact (SingleGap.rows f hp one small t t (by omega) le_rfl (i+1) (by omega) fit _).mp
    ⟨row.1,x,hx,congrArg Nat.succ (row.2 x hx)⟩

include hp one small in
theorem gap_link (a : ↥U) (g : ℕ) : link f 1 a a g ↔ SingleGap.Gap f g := by
  have h := collision_flat f hp small
  let S := places f ⟨g+1⟩ 1
  let p : ↥S := ⟨(0,a),show 0+1 ≤ g+1 by omega⟩
  let q : ↥S := ⟨(g,a),show g+1 ≤ g+1 from le_rfl⟩
  have eq := order f (g+1) 1 hp (by decide) h p q
  have first := (named f (g+1) 1 hp (by decide) h p).1
  have last := (named f (g+1) 1 hp (by decide) h q).1
  have xeq := selected_row f (g+1) hp one small 0 p.property a
  have yeq := selected_row f (g+1) hp one small g q.property a
  have reach : (machine f ⟨g+1⟩).pairGraph.reaches
      (representative f (g+1) 1 hp (by decide) h p)
      (representative f (g+1) 1 hp (by decide) h q) ↔
      GapMaximum.stackLink f (SingleGap.selector f) (g+1) 1 (g+1) := by
    unfold GapMaximum.stackLink
    change representative f (g+1) 1 hp (by decide) h p = SingleGap.selector f (g+1) 1 at xeq
    change representative f (g+1) 1 hp (by decide) h q = SingleGap.selector f (g+1) (g+1) at yeq
    rw [xeq,yeq]
  constructor
  · intro edge
    refine ⟨?_,reach.mp ((eq.mp ⟨Nat.zero_le g,edge⟩).2)⟩
    by_contra bad
    have zero : g = 0 := by omega
    rw [zero] at edge
    exact (strict f 1 hp (by decide) h).1 a edge
  · rintro ⟨pos,path⟩
    have ne : representative f (g+1) 1 hp (by decide) h p ≠
        representative f (g+1) 1 hp (by decide) h q := by
      intro same
      obtain ⟨x,hx⟩ := LiftReach.scc_nonempty first.1.1
      have hx' := hx
      rw [same] at hx'
      have bad : 0 = g := (first.2 x hx).symm.trans (last.2 x hx')
      omega
    exact (eq.mpr ⟨ne,reach.mpr path⟩).2

include hp one small in
theorem gap_cost (a : ↥U) (d : ℕ) :
    cost₁ a a = some d ↔ SingleGap.Gap f d ∧ ∀ g, SingleGap.Gap f g → d ≤ g := by
  have m := PositionWalk.minimum (link f 1)
  have iffGap := gap_link f hp one small a
  constructor
  · intro edge
    refine ⟨(iffGap d).mp (m.1 a a d edge),?_⟩
    intro g hg
    obtain ⟨e,eq,le⟩ := m.2 a a g ((iffGap g).mpr hg)
    exact (Option.some.inj (edge.symm.trans eq)).trans_le le
  · rintro ⟨hd,least⟩
    obtain ⟨e,eq,le⟩ := m.2 a a d ((iffGap d).mpr hd)
    have ge := least e ((iffGap e).mp (m.1 a a e eq))
    exact eq.trans (congrArg some (le_antisymm le ge))

include hp one small in
theorem one_type (a : ↥U) :
    (cost₁ a a = none ∧ ∀ n, 1 ≤ n → H f n = 1 ∧ BudgetWalk.B cost₁ (n-1) = 1) ∨
    ∃ d, 0 < d ∧ cost₁ a a = some d ∧ ∀ n, 1 ≤ n →
      H f n = 1+(n-1)/d ∧ BudgetWalk.B cost₁ (n-1) = 1+(n-1)/d ∧ H f (n+d) = H f n+1 := by
  have agree := fun n hn => (exact_budget f n hp (collision_flat f hp small) hn).2
  rcases SingleGap.dichotomy f hp one small with ⟨noneGap,law⟩ | ⟨d,hd,least,law,_⟩
  · exact Or.inl ⟨(PositionWalk.absent _ a a).mpr
      (fun g h => noneGap g ((gap_link f hp one small a g).mp h)),
      fun n hn => ⟨law n hn,(agree n hn).symm.trans (law n hn)⟩⟩
  · exact Or.inr ⟨d,hd.1,(gap_cost f hp one small a d).mpr ⟨hd,least⟩,
      fun n hn => ⟨law n hn,(agree n hn).symm.trans (law n hn),
        SingleGap.step f hp one small d hd least n hn⟩⟩

end P2A.StableCycle
