import P2A.StableBudget
import P2A.SuffixReach

/-! # An exact suffix maximum for critical chain height

Only designated visits are counted. The gap between successive designated
visits can contain other critical components. Offsets start at zero.
-/

namespace P2A.SuffixMaximum
open P2A.Core P2A.Cascade P2A.CriticalLift P2A.StableLinkOrder
open P2A.SuffixClasses (stackFamily)
open P2A.StableRemainder (remaining K)
open P2A.ChainRate (H)
open P2A.BudgetWalk (Ba)
open scoped Classical

universe u v
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t L b : ℕ) (hp : 0 < CriticalSequence.R f) (st : StableCounts.Stable f L b)

local notation "T" => (Depth.mk t)
local notation "V" => (Pair (Stack f T))
local notation "G" => (Machine.pairGraph (machine f T))
local notation "Ty" => (StableTypes.family f (Depth.mk L) L)
local notation "P" => (places f T L)
local notation "W" => (link f L)
local notation "R" => (rep f T L b hp st)
local notation "B" => (Ba (PositionWalk.cost W))

def After (C : Set V) (k : ℕ) : Prop :=
  ∃ ds, LiftChains.Chain G ds ∧
    (∀ D ∈ ds, remaining f t D < L ∧ (G).reaches C D) ∧ k ≤ ds.length

def Witness (a : ↥Ty) (k j : ℕ) : Prop :=
  ∃ h : 0 + L ≤ j, ∃ C, TypeLinks.Typed f ⟨j⟩ L 0 h a C ∧ After f j L C k

noncomputable def m (a : ↥Ty) (k : ℕ) : Option ℕ :=
  if h : ∃ j, Witness f L a k j then some (Nat.find h) else none

theorem missing (a : ↥Ty) (k : ℕ) :
    m f L a k = none ↔ ∀ j, ¬ Witness f L a k j := by
  unfold m
  by_cases h : ∃ j, Witness f L a k j
  · rw [dif_pos h]
    exact ⟨(fun e => nomatch e),fun bad => (bad h.choose h.choose_spec).elim⟩
  · rw [dif_neg h]
    exact ⟨fun _ j w => h ⟨j,w⟩,fun _ => rfl⟩

theorem least (a : ↥Ty) (k j : ℕ) :
    m f L a k = some j ↔ Witness f L a k j ∧ ∀ r, Witness f L a k r → j ≤ r := by
  unfold m
  by_cases h : ∃ r, Witness f L a k r
  · rw [dif_pos h,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h,fun _ hr => Nat.find_min' h hr⟩
    · rintro ⟨hj,minimal⟩
      exact Nat.le_antisymm (Nat.find_min' h hj) (minimal _ (Nat.find_spec h))
  · rw [dif_neg h]
    simp [show ¬ Witness f L a k j from fun w => h ⟨j,w⟩]

theorem depth_le {a : ↥Ty} {k j : ℕ} (w : Witness f L a k j) :
    ∃ d, m f L a k = some d ∧ L ≤ d ∧ d ≤ j := by
  have h : ∃ r, Witness f L a k r := ⟨j,w⟩
  refine ⟨Nat.find h,by simp [m,h],?_,Nat.find_min' h w⟩
  obtain ⟨fit,_⟩ := Nat.find_spec h
  exact (Nat.zero_add L).ge.trans fit

include hp st in
theorem at_zero (a : ↥Ty) : m f L a 0 = some L := by
  apply (least f L a 0 L).mpr
  constructor
  · have fit : 0 + L ≤ L := (Nat.zero_add L).le
    obtain ⟨C,hc,_⟩ := TypeLinks.type_unique f ⟨L⟩ L b hp st 0 fit a
    exact ⟨fit,C,hc,[],LiftChains.nil_chain _,by simp,le_rfl⟩
  · rintro j ⟨h,_⟩
    omega

/-! ## A. Suffix transport at exactly the retained depth -/

theorem level {C : Set V} (hc : Critical G C) :
    1 ≤ remaining f t C ∧ remaining f t C ≤ t ∧
    C ∈ stackFamily f T (remaining f t C) := by
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc.1
  have e := StableRemainder.remaining_eq f t hc.1 hx
  refine ⟨(CyclicLayer.layer f T x).pos.trans_le e.ge,?_,hc,?_⟩
  · exact e.le.trans (CyclicLayer.layer f T x).le
  · intro y hy
    exact (StableRemainder.remaining_eq f t hc.1 hy).symm

theorem tag_list (r : ℕ) (ds : List (Set V))
    (ok : ∀ D ∈ ds, Critical G D ∧ remaining f t D ≤ r) :
    ∃ xs : List (Σ j : Layer ⟨r⟩, ↥(stackFamily f T j.val)),
      xs.map (fun x => x.2.val) = ds := by
  induction ds with
  | nil => exact ⟨[],rfl⟩
  | cons D ds ih =>
    obtain ⟨hc,le⟩ := ok D List.mem_cons_self
    obtain ⟨pos,_,fam⟩ := level f t hc
    obtain ⟨xs,eq⟩ := ih (fun E h => ok E (List.mem_cons_of_mem _ h))
    exact ⟨⟨⟨remaining f t D,pos,le⟩,⟨D,fam⟩⟩ :: xs,congrArg (D :: ·) eq⟩

theorem tags (r k : ℕ) (fit : L ≤ r) (C : Set V) :
    After f t L C k ↔
      ∃ xs : List (Σ j : Layer ⟨r⟩, ↥(stackFamily f T j.val)),
        xs.Nodup ∧ xs.Pairwise (fun x y => (G).reaches x.2.val y.2.val) ∧
        (∀ x ∈ xs, x.1.val < L ∧ (G).reaches C x.2.val) ∧ k ≤ xs.length := by
  let U := (Σ j : Layer ⟨r⟩, ↥(stackFamily f T j.val))
  let val : U → Set V := fun x => x.2.val
  have inj : Function.Injective val := SuffixReach.forget_injective f T ⟨r⟩
  have nd (xs : List U) : (xs.map val).Nodup ↔ xs.Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.nodup_cons,List.mem_map,inj.eq_iff,ih]
  have lev (x : U) : remaining f t (val x) = x.1.val := by
    obtain ⟨y,hy⟩ := LiftReach.scc_nonempty x.2.property.1.1
    exact (StableRemainder.remaining_eq f t x.2.property.1.1 hy).trans (x.2.property.2 y hy)
  constructor
  · rintro ⟨ds,ch,low,sz⟩
    obtain ⟨xs,rfl⟩ := tag_list f t r ds
      (fun D h => ⟨ch.1 D h,(low D h).1.le.trans fit⟩)
    refine ⟨xs,(nd xs).mp ch.2.1,List.pairwise_map.mp ch.2.2,?_,by simpa using sz⟩
    intro x hx
    have h := low (val x) (List.mem_map_of_mem (f := val) hx)
    exact ⟨(lev x) ▸ h.1,h.2⟩
  · rintro ⟨xs,distinct,pw,low,sz⟩
    refine ⟨xs.map val,⟨?_,(nd xs).mpr distinct,List.pairwise_map.mpr pw⟩,?_,by simpa using sz⟩
    · intro D h
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact x.2.property.1
    · intro D h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact ⟨(lev x).symm ▸ (low x hx).1,(low x hx).2⟩

include hp in
theorem suffix (r i k : ℕ) (last : i+r = t) (fit : L ≤ r) (j : Layer ⟨r⟩)
    (C : stackFamily f T j.val) :
    After f t L C.val k ↔
      After f r L (SuffixReach.project f T ⟨r⟩ i last hp j C).val k := by
  let E := SuffixReach.tagged f T ⟨r⟩ i last hp
  rw [tags f t L r k fit,tags f r L r k fit]
  constructor
  · rintro ⟨xs,nd,pw,low,sz⟩
    obtain ⟨len,_,hn,hp'⟩ := SuffixReach.forward f T ⟨r⟩ i last hp xs
    refine ⟨xs.map E,hn.mpr nd,hp'.mpr pw,?_,sz.trans len.ge⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨(low x hx).1,(SuffixReach.reach f T ⟨r⟩ i last hp j x.1 C x.2).mp (low x hx).2⟩
  · rintro ⟨ys,nd,pw,low,sz⟩
    obtain ⟨len,_,hn,hp'⟩ := SuffixReach.backward f T ⟨r⟩ i last hp ys
    refine ⟨ys.map E.symm,hn.mpr nd,hp'.mpr pw,?_,sz.trans len.ge⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    refine ⟨(low y hy).1,?_⟩
    apply (SuffixReach.reach f T ⟨r⟩ i last hp j y.1 C
      ((SuffixReach.project f T ⟨r⟩ i last hp y.1).symm y.2)).mpr
    rw [Equiv.apply_symm_apply]
    exact (low y hy).2

theorem rep_depth (p : ↥P) : remaining f t (R p) = t - p.val.1 := by
  have h := (names_layer f T L (rep_names f T L b hp st p)).1
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty h.1.1
  exact (StableRemainder.remaining_eq f t h.1.1 hx).trans (h.2 x hx)

theorem transport (p : ↥P) (k j : ℕ) (last : p.val.1 + j = t) :
    After f t L (R p) k ↔ Witness f L p.val.2 k j := by
  have fit : p.val.1 + L ≤ t := p.property
  have hl : 0 < L := st.1.1
  have le : L ≤ j := by omega
  let J : Layer ⟨j⟩ := ⟨j,by omega,le_rfl⟩
  have mem : R p ∈ stackFamily f T j := by
    have h := (names_layer f T L (rep_names f T L b hp st p)).1
    change R p ∈ stackFamily f T (t - p.val.1) at h
    rwa [show t - p.val.1 = j by omega] at h
  let C : stackFamily f T J.val := ⟨R p,mem⟩
  let D := (SuffixReach.project f T ⟨j⟩ p.val.1 last hp J C).val
  have h0 : 0 + L ≤ j := by omega
  have typed : TypeLinks.Typed f ⟨j⟩ L 0 h0 p.val.2 D := by
    have eq : TypeLinks.project f T ⟨j⟩ p.val.1 last.le (R p) = D :=
      (SuffixReach.fibre f T ⟨j⟩ p.val.1 last hp J C).1
    rw [← eq]
    exact TypeLinks.project_type f T ⟨j⟩ p.val.1 last.le L b hp st 0 h0 fit p.val.2
      (rep_names f T L b hp st p)
  have corr := suffix f t L hp j p.val.1 k last le J C
  constructor
  · exact fun h => ⟨h0,D,typed,corr.mp h⟩
  · rintro ⟨_,D',typed',after'⟩
    have e : D' = D :=
      (TypeLinks.type_unique f ⟨j⟩ L b hp st 0 h0 p.val.2).unique typed' typed
    rw [e] at after'
    exact corr.mpr after'

/-! ## B. Exact terminal placement for the endpoint optimum -/

theorem end_route {Y : Type v} (rel : Y → Y → ℕ → Prop)
    (z : ℕ × Y) (xs : List (ℕ × Y))
    (pw : (xs ++ [z]).Pairwise (PositionWalk.Step rel)) :
    ∃ x ys, xs ++ [z] = x :: ys ∧ PositionWalk.Route rel z x ys := by
  induction xs with
  | nil => exact ⟨z,[],rfl,rfl⟩
  | cons x xs ih =>
    rw [List.cons_append,List.pairwise_cons] at pw
    obtain ⟨y,ys,e,r⟩ := ih pw.2
    have head := pw.1 y (by rw [e]; exact List.mem_cons_self)
    exact ⟨x,y :: ys,congrArg (x :: ·) e,head,r⟩

theorem align {Y : Type v} (rel : Y → Y → ℕ → Prop)
    {s a : Y} {c n : ℕ} (walk : BudgetWalk.Walk (PositionWalk.cost rel) s a c n)
    (i : ℕ) :
    ∃ ys xs, (i,s) :: ys = xs ++ [(i+c,a)] ∧ xs.length+1 = n ∧
      PositionWalk.Route rel (i+c,a) (i,s) ys := by
  induction walk with
  | single => exact ⟨[],[],rfl,rfl,rfl⟩
  | @snoc b a q n d prev edge ih =>
    obtain ⟨ys,xs,eq,len,r⟩ := ih
    have step : PositionWalk.Step rel (i+q,b) (i+(q+d),a) := by
      refine ⟨by dsimp; omega,?_⟩
      change rel b a (i+(q+d)-(i+q))
      rw [show i+(q+d)-(i+q) = d by omega]
      exact (PositionWalk.minimum rel).1 b a d edge
    refine ⟨ys ++ [(i+(q+d),a)],(i,s) :: ys,rfl,?_,PositionWalk.extend rel r step⟩
    rw [eq,List.length_append]
    simp [len]

include hp st in
theorem score_max (a : ↥Ty) (n : ℕ) :
    PositionWalk.Score W a n (B a n) ∧
    ∀ k, PositionWalk.Score W a n k → k ≤ B a n := by
  have up := (StableBudget.graph f L b hp st).2
  obtain ⟨ok,hi⟩ := BudgetWalk.end_spec _ _ up a n
  have conv := PositionWalk.correspondence W _ (PositionWalk.minimum W) a n
  exact ⟨(conv _).mpr ok,fun k h => hi k ((conv k).mp h)⟩

theorem prefix_le (p : ↥P) (cs : List (Set V))
    (ch : LiftChains.Chain G (cs ++ [R p]))
    (good : ∀ C ∈ cs, C ∈ stable f T L) (n : ℕ) (le : p.val.1 ≤ n) :
    cs.length + 1 ≤ B p.val.2 n := by
  obtain ⟨ps,rfl⟩ := decode f T L b hp st cs good
  have ch' : LiftChains.Chain G ((ps ++ [p]).map R) := by
    simpa only [List.map_append,List.map_cons,List.map_nil] using ch
  have pw := (StableBudget.before_list f t L _).mp ((chain_iff f T L b hp st _).mpr ch')
  simp only [List.map_append,List.map_cons,List.map_nil] at pw
  obtain ⟨x,xs,e,r⟩ := end_route W p.val (ps.map Subtype.val) pw
  apply (score_max f L b hp st p.val.2 n).2
  refine ⟨x,xs,p.val.1,r,?_,fun y hy => ((PositionWalk.bounds W r).2.2 y hy).trans le⟩
  rw [← e]
  simp

theorem prefix_at (p : ↥P) :
    ∃ cs, LiftChains.Chain G (cs ++ [R p]) ∧
      (∀ C ∈ cs, C ∈ stable f T L) ∧ cs.length + 1 = B p.val.2 p.val.1 := by
  letI : Nonempty ↥Ty := StableBudget.inhabited_types f L b st
  have up := (StableBudget.graph f L b hp st).2
  obtain ⟨s,c,walk,le⟩ := (BudgetWalk.end_spec _ _ up p.val.2 p.val.1).1
  obtain ⟨ys,xs,e,len,r⟩ := align W walk (p.val.1-c)
  rw [Nat.sub_add_cancel le] at e r
  change (p.val.1-c,s) :: ys = xs ++ [p.val] at e
  change PositionWalk.Route W p.val (p.val.1-c,s) ys at r
  have fit : p.val.1 + L ≤ t := p.property
  have inside : ∀ x ∈ xs, x ∈ P := by
    intro x hx
    have mem : x ∈ (p.val.1-c,s) :: ys := by rw [e]; exact List.mem_append_left _ hx
    have bd := (PositionWalk.bounds W r).2.2 x mem
    change x.1 + L ≤ t
    omega
  obtain ⟨ps,eq⟩ := StableBudget.attach_list P xs inside
  have pw := PositionWalk.pairwise W (StableBudget.additive f L b hp st) r
  rw [e,← eq] at pw
  have before : (ps ++ [p]).Pairwise (Before f T L) := by
    apply (StableBudget.before_list f t L _).mpr
    simpa only [List.map_append,List.map_cons,List.map_nil] using pw
  refine ⟨ps.map R,?_,map_stable f T L b hp st ps,?_⟩
  · simpa only [List.map_append,List.map_cons,List.map_nil] using
      (chain_iff f T L b hp st _).mp before
  · rw [← eq,List.length_map] at len
    rwa [List.length_map]

/-! ## C. The last stable visit and the entirely early alternative -/

theorem prior {C D : Set V} (hc : Critical G C) (hd : Critical G D)
    (path : (G).reaches C D) :
    remaining f t D ≤ remaining f t C := by
  obtain ⟨x,hx,y,hy,n,⟨r⟩⟩ := path
  rw [StableRemainder.remaining_eq f t hc.1 hx,StableRemainder.remaining_eq f t hd.1 hy]
  exact CyclicLayer.layer_walk f T r

theorem last_visit (cs : List (Set V)) (ch : LiftChains.Chain G cs) :
    (∀ D ∈ cs, remaining f t D < L) ∨
    ∃ pre C ds, cs = pre ++ C :: ds ∧ (∀ D ∈ pre, D ∈ stable f T L) ∧
      C ∈ stable f T L ∧ ∀ D ∈ ds, remaining f t D < L := by
  induction cs with
  | nil => exact Or.inl (by simp)
  | cons C cs ih =>
    obtain ⟨hc,_,paths,tail⟩ := LiftChains.chain_cons.mp ch
    rcases ih tail with early | ⟨pre,D,ds,eq,good,hd,low⟩
    · by_cases le : L ≤ remaining f t C
      · exact Or.inr ⟨[],C,cs,rfl,by simp,(StableBudget.stable_remaining f t L hc).mpr le,early⟩
      · exact Or.inl (List.forall_mem_cons.mpr ⟨Nat.lt_of_not_le le,early⟩)
    · have mem : D ∈ cs := by rw [eq]; simp
      have le := ((StableBudget.stable_remaining f t L hd.1).mp hd).trans
        (prior f t hc hd.1 (paths D mem))
      exact Or.inr ⟨C :: pre,D,ds,congrArg (C :: ·) eq,
        List.forall_mem_cons.mpr ⟨(StableBudget.stable_remaining f t L hc).mpr le,good⟩,hd,low⟩

theorem cut (pre ds : List (Set V)) (C : Set V)
    (ch : LiftChains.Chain G (pre ++ C :: ds)) :
    LiftChains.Chain G (pre ++ [C]) ∧ LiftChains.Chain G (C :: ds) := by
  induction pre with
  | nil =>
    have hc := (LiftChains.chain_cons.mp ch).1
    exact ⟨by simpa [LiftChains.Chain] using hc,ch⟩
  | cons D pre ih =>
    obtain ⟨hd,ne,reach,tail⟩ := LiftChains.chain_cons.mp ch
    obtain ⟨frontPart,rest⟩ := ih tail
    have sub : ∀ X ∈ pre ++ [C], X ∈ pre ++ C :: ds := by
      intro X h
      rcases List.mem_append.mp h with mem | mem
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp mem)))
    exact ⟨LiftChains.chain_cons.mpr
      ⟨hd,fun h => ne (sub D h),fun X h => reach X (sub X h),frontPart⟩,rest⟩

include hp in
theorem early_only (fit : L ≤ t) (cs : List (Set V)) (ch : LiftChains.Chain G cs)
    (early : ∀ D ∈ cs, remaining f t D < L) :
    cs.length ≤ H f (L-1) := by
  by_cases hr : 0 < L-1
  · have last : t-(L-1) + (L-1) = t := by omega
    refine ChainRate.part_le f hp T ⟨L-1⟩ (t-(L-1)) last.le hr cs
      ⟨?_,ch.2⟩
    intro D h
    obtain ⟨pos,_,fam⟩ := level f t (ch.1 D h)
    have le : remaining f t D ≤ L-1 := Nat.le_sub_one_of_lt (early D h)
    exact ⟨ch.1 D h,SuffixReach.contained f T ⟨L-1⟩ (t-(L-1)) last
      ⟨remaining f t D,pos,le⟩ ⟨D,fam⟩⟩
  · cases cs with
    | nil => exact Nat.zero_le _
    | cons D ds =>
      have pos := (level f t (ch.1 D List.mem_cons_self)).1
      have low := early D List.mem_cons_self
      omega

def Term (n : ℕ) : Prop :=
  ∃ (a : ↥Ty) (k d : ℕ), k ≤ K f L ∧ m f L a k = some d ∧
    d ≤ t ∧ B a (t-d) + k = n

theorem charge (fit : L ≤ t) (p : ↥P) (pre ds : List (Set V))
    (ch : LiftChains.Chain G (pre ++ R p :: ds))
    (good : ∀ C ∈ pre, C ∈ stable f T L) (low : ∀ D ∈ ds, remaining f t D < L) :
    ∃ n, Term f t L n ∧ (pre ++ R p :: ds).length ≤ n := by
  obtain ⟨front,rest⟩ := cut f t pre ds (R p) ch
  obtain ⟨_,_,reach,tail⟩ := LiftChains.chain_cons.mp rest
  have bound := StableRemainder.early_bound f t hp L st.1.1 fit tail
  have keep : (ds.filter fun D => decide (remaining f t D < L)) = ds :=
    List.filter_eq_self.mpr (fun D h => decide_eq_true (low D h))
  rw [keep] at bound
  have cap : p.val.1 + L ≤ t := p.property
  have w := (transport f t L b hp st p ds.length (t-p.val.1) (by omega)).mp
    ⟨ds,tail,fun D h => ⟨low D h,reach D h⟩,le_rfl⟩
  obtain ⟨d,eq,_,le⟩ := depth_le f L w
  have frontPart := prefix_le f t L b hp st p pre front good (t-d) (by omega)
  refine ⟨_,⟨p.val.2,ds.length,d,bound,eq,by omega,rfl⟩,?_⟩
  rw [List.length_append,List.length_cons]
  omega

include hp st in
theorem upper (fit : L ≤ t) :
    H f t ≤ H f (L-1) ∨ ∃ n, Term f t L n ∧ H f t ≤ n := by
  rw [ChainRate.at_pos f t (st.1.1.trans fit)]
  obtain ⟨cs,ch,len⟩ := LiftChains.maximum_attained G
  rw [← len]
  rcases last_visit f t L cs ch with low | ⟨pre,C,ds,rfl,good,stableC,early⟩
  · exact Or.inl (early_only f t L hp fit cs ch low)
  · obtain ⟨p,h,_⟩ := name_unique f T L b hp st stableC
    have eq := (rep_iff f T L b hp st p C).mpr h
    rw [← eq] at ch ⊢
    exact Or.inr (charge f t L b hp st fit p pre ds ch good early)

/-! ## D. Join at the exact representative, counting it once -/

theorem splice (pre ds : List (Set V)) (C : Set V)
    (front : LiftChains.Chain G (pre ++ [C])) (high : C ∈ stable f T L)
    (tail : LiftChains.Chain G ds)
    (low : ∀ D ∈ ds, remaining f t D < L ∧ (G).reaches C D) :
    LiftChains.Chain G (pre ++ C :: ds) := by
  have le := (StableBudget.stable_remaining f t L high.1).mp high
  induction pre with
  | nil =>
    exact LiftChains.chain_cons.mpr
      ⟨high.1,fun h => (Nat.not_lt_of_ge le) (low C h).1,fun D h => (low D h).2,tail⟩
  | cons X pre ih =>
    obtain ⟨hx,ne,reach,rest⟩ := LiftChains.chain_cons.mp front
    have path := reach C (by simp)
    have height := le.trans (prior f t hx high.1 path)
    refine LiftChains.chain_cons.mpr ⟨hx,?_,?_,ih rest⟩
    · intro mem
      rcases List.mem_append.mp mem with h | h
      · exact ne (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with eq | later
        · exact ne (by simp [eq])
        · exact (Nat.not_lt_of_ge height) (low X later).1
    · intro D mem
      rcases List.mem_append.mp mem with h | h
      · exact reach D (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with eq | later
        · exact eq.symm ▸ path
        · exact LiftChains.connect high.1.1 path (low D later).2

theorem realize (p : ↥P) (k : ℕ) (w : After f t L (R p) k) :
    B p.val.2 p.val.1 + k ≤ H f t := by
  obtain ⟨pre,front,_,len⟩ := prefix_at f t L b hp st p
  obtain ⟨ds,tail,low,size⟩ := w
  have high := (names_layer f T L (rep_names f T L b hp st p)).2
  have ch := splice f t L pre ds (R p) front high tail low
  have fit : p.val.1 + L ≤ t := p.property
  have hl : 0 < L := st.1.1
  rw [ChainRate.at_pos f t (by omega)]
  apply le_trans _ (LiftChains.le_maximum ch)
  rw [List.length_append,List.length_cons]
  omega

include hp st in
theorem lower {n : ℕ} (term : Term f t L n) : n ≤ H f t := by
  obtain ⟨a,k,d,_,eq,le,rfl⟩ := term
  have w := ((least f L a k d).mp eq).1
  have fit : L ≤ d := by obtain ⟨h,_⟩ := w; omega
  let p : ↥P := ⟨(t-d,a),show (t-d)+L ≤ t by omega⟩
  have after := (transport f t L b hp st p k d (Nat.sub_add_cancel le)).mpr w
  exact realize f t L b hp st p k after

include hp in
theorem early_lower (fit : L ≤ t) : H f (L-1) ≤ H f t :=
  ChainRate.monotone f hp ((Nat.sub_le L 1).trans fit)

/-! ## E. Exact maximum and its boundaries -/

include hp st in
theorem term_zero (fit : L ≤ t) (a : ↥Ty) : Term f t L (B a (t-L)) :=
  ⟨a,0,L,Nat.zero_le _,at_zero f L b hp st a,fit,Nat.add_zero _⟩

include hp st in
theorem inner (fit : L ≤ t) :
    Term f t L (BudgetWalk.best (Term f t L)) ∧
      ∀ n, Term f t L n → n ≤ BudgetWalk.best (Term f t L) := by
  obtain ⟨a⟩ := StableBudget.inhabited_types f L b st
  exact BudgetWalk.best_spec _ ⟨_,term_zero f t L b hp st fit a⟩ (H f t)
    (fun _ h => lower f t L b hp st h)

include hp st in
theorem tail (fit : L ≤ t) :
    H f t = max (H f (L-1)) (BudgetWalk.best (Term f t L)) := by
  obtain ⟨att,hi⟩ := inner f t L b hp st fit
  apply Nat.le_antisymm
  · rcases upper f t L b hp st fit with early | ⟨n,term,le⟩
    · exact early.trans (le_max_left _ _)
    · exact le.trans ((hi n term).trans (le_max_right _ _))
  · exact max_le (early_lower f t L hp fit) (lower f t L b hp st att)

theorem absent (a : ↥Ty) (k : ℕ) (h : m f L a k = none) :
    ¬ ∃ d, m f L a k = some d ∧ d ≤ t := by
  simp [h]

include hp st in
theorem zero_capacity (fit : L ≤ t) (empty : K f L = 0) :
    H f t = BudgetWalk.B (PositionWalk.cost W) (t-L) := by
  obtain ⟨lo,hi⟩ := StableBudget.height_bounds f t L b hp st fit
  rw [empty,Nat.add_zero] at hi
  exact Nat.le_antisymm hi lo

include hp in
theorem first_layer (cert : StableCounts.Stable f 1 b) (fit : 1 ≤ t) :
    H f t = BudgetWalk.B (PositionWalk.cost (link f 1)) (t-1) :=
  zero_capacity f t 1 b hp cert fit (by simp [StableRemainder.K])

theorem threshold_terms (n : ℕ) :
    Term f L L n ↔
      ∃ (a : ↥Ty) (k : ℕ), k ≤ K f L ∧ m f L a k = some L ∧ B a 0 + k = n := by
  constructor
  · rintro ⟨a,k,d,bound,eq,le,len⟩
    obtain ⟨fit,_⟩ := ((least f L a k d).mp eq).1
    have ed : d = L := by omega
    subst d
    exact ⟨a,k,bound,eq,by simpa using len⟩
  · rintro ⟨a,k,bound,eq,len⟩
    exact ⟨a,k,L,bound,eq,le_rfl,by simpa using len⟩

include hp st in
theorem threshold :
    H f L = max (H f (L-1)) (BudgetWalk.best (fun n =>
      ∃ (a : ↥Ty) (k : ℕ), k ≤ K f L ∧ m f L a k = some L ∧ B a 0 + k = n)) := by
  have e := funext (fun n => propext (threshold_terms f L n))
  exact (tail f L L b hp st le_rfl).trans (congrArg (fun p => max (H f (L-1)) (BudgetWalk.best p)) e)

end P2A.SuffixMaximum
