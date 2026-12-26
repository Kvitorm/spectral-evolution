import P2A.StableCycle
import P2A.ChainPeriod
import P2A.JordanHeight

/-! Exact suffix scores at an arbitrary positive flat cut.
The ambient delay is SuffixMaximum.m throughout. -/
namespace P2A.LaterTail
open P2A.Core P2A.Cascade P2A.CriticalLift P2A.StableLinkOrder
open P2A.SuffixClasses (stackFamily)
open P2A.StableRemainder (remaining K)
open P2A.ChainRate (H)
open P2A.SuffixMaximum (After Witness m Term)
open Filter
open scoped Classical Topology Matrix.Norms.Operator P2A.TopTransport

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L) (flat : StableCycle.Flat f L)

section Scores
local notation "T" => (Depth.mk t)
local notation "V" => (Pair (Stack f T))
local notation "G" => (Machine.pairGraph (machine f T))
local notation "Ty" => (StableTypes.family f (Depth.mk L) L)
local notation "P" => (places f T L)
local notation "W" => (link f L)
local notation "R" => (StableCycle.representative f t L hp hl flat)
local notation "B" => (BudgetWalk.Ba (PositionWalk.cost W))

include hp hl flat in
theorem noSuffix (a : ↥Ty) : m f L a 0 = some L := by
  apply (SuffixMaximum.least f L a 0 L).mpr
  constructor
  · have fit : 0 + L ≤ L := (Nat.zero_add L).le
    obtain ⟨C,hc,_⟩ := TailThreshold.type_unique f ⟨L⟩ L hp hl flat 0 fit a
    exact ⟨fit,C,hc,[],LiftChains.nil_chain _,by simp,le_rfl⟩
  · rintro j ⟨h,_⟩
    omega

/-- Truncating at the offset preserves the actual type. The converse uses
uniqueness in depth j, so it also applies to the least witness. -/
theorem atOffset (p : ↥P) (k j : ℕ) (last : p.val.1 + j = t) :
    After f t L (R p) k ↔ Witness f L p.val.2 k j := by
  have fit : p.val.1 + L ≤ t := p.property
  have le : L ≤ j := by omega
  let J : Layer ⟨j⟩ := ⟨j,by omega,le_rfl⟩
  have src := StableCycle.named f t L hp hl flat p
  have mem : R p ∈ stackFamily f T j := by
    have h := (names_layer f T L src).1
    change R p ∈ stackFamily f T (t - p.val.1) at h
    rwa [show t - p.val.1 = j by omega] at h
  let C : stackFamily f T J.val := ⟨R p,mem⟩
  let D := (SuffixReach.project f T ⟨j⟩ p.val.1 last hp J C).val
  have h0 : 0 + L ≤ j := by omega
  have typed : TypeLinks.Typed f ⟨j⟩ L 0 h0 p.val.2 D := by
    have eq : TypeLinks.project f T ⟨j⟩ p.val.1 last.le (R p) = D :=
      (SuffixReach.fibre f T ⟨j⟩ p.val.1 last hp J C).1
    rw [← eq]
    exact ⟨(TypeLinks.project_row f T ⟨j⟩ p.val.1 last.le hp 0 (hl.trans_le le) src.1).1,
      (TypeLinks.image_twice f T ⟨j⟩ p.val.1 last.le ⟨L⟩ 0 h0 fit (R p)).trans src.2⟩
  have corr := SuffixMaximum.suffix f t L hp j p.val.1 k last le J C
  constructor
  · exact fun h => ⟨h0,D,typed,corr.mp h⟩
  · rintro ⟨_,E,hE,afterE⟩
    have e : E = D :=
      (TailThreshold.type_unique f ⟨j⟩ L hp hl flat 0 h0 p.val.2).unique hE typed
    rw [e] at afterE
    exact corr.mpr afterE

theorem frontBound (p : ↥P) (cs : List (Set V))
    (ch : LiftChains.Chain G (cs ++ [R p]))
    (good : ∀ C ∈ cs, C ∈ stable f T L) (n : ℕ) (le : p.val.1 ≤ n) :
    cs.length + 1 ≤ B p.val.2 n := by
  have fit : p.val.1 + L ≤ t := p.property
  have model := StableCycle.presents f t L hp hl flat (by omega)
  have coded : ∃ ps : List ↥P, ps.map R = cs := by
    clear ch
    induction cs with
    | nil => exact ⟨[],rfl⟩
    | cons C cs ih =>
      obtain ⟨q,hq⟩ := StableCycle.cover f t L hp hl flat (good C List.mem_cons_self)
      obtain ⟨qs,eq⟩ := ih (fun D hd => good D (List.mem_cons_of_mem _ hd))
      exact ⟨q :: qs,congrArg₂ List.cons hq eq⟩
  obtain ⟨ps,rfl⟩ := coded
  have ch' : LiftChains.Chain G ((ps ++ [p]).map R) := by
    simpa only [List.map_append,List.map_cons,List.map_nil] using ch
  have pw : ((ps ++ [p]).map Subtype.val).Pairwise (PositionWalk.Step W) := by
    rw [List.pairwise_map]
    exact (StableBudget.presentation_order f t L W P R model _).mpr ch'
  simp only [List.map_append,List.map_cons,List.map_nil] at pw
  obtain ⟨x,xs,e,r⟩ := SuffixMaximum.end_route W p.val (ps.map Subtype.val) pw
  apply (BudgetWalk.end_spec _ _ (StableCycle.ranked f L hp hl flat) p.val.2 n).2
  apply (PositionWalk.correspondence W _ (PositionWalk.minimum W) p.val.2 n _).mp
  refine ⟨x,xs,p.val.1,r,?_,fun y hy => ((PositionWalk.bounds W r).2.2 y hy).trans le⟩
  rw [← e]
  simp

theorem withLast (fit : L ≤ t) (p : ↥P) (pre ds : List (Set V))
    (ch : LiftChains.Chain G (pre ++ R p :: ds))
    (good : ∀ C ∈ pre, C ∈ stable f T L) (low : ∀ D ∈ ds, remaining f t D < L) :
    ∃ n, Term f t L n ∧ (pre ++ R p :: ds).length ≤ n := by
  obtain ⟨front,rest⟩ := SuffixMaximum.cut f t pre ds (R p) ch
  obtain ⟨_,_,reach,tail⟩ := LiftChains.chain_cons.mp rest
  have bound := StableRemainder.early_bound f t hp L hl fit tail
  have keep : (ds.filter fun D => decide (remaining f t D < L)) = ds :=
    List.filter_eq_self.mpr (fun D h => decide_eq_true (low D h))
  rw [keep] at bound
  have cap : p.val.1 + L ≤ t := p.property
  have w := (atOffset f t L hp hl flat p ds.length (t-p.val.1) (by omega)).mp
    ⟨ds,tail,fun D h => ⟨low D h,reach D h⟩,le_rfl⟩
  obtain ⟨d,eq,_,le⟩ := SuffixMaximum.depth_le f L w
  have frontPart := frontBound f t L hp hl flat p pre front good (t-d) (by omega)
  refine ⟨_,⟨p.val.2,ds.length,d,bound,eq,by omega,rfl⟩,?_⟩
  rw [List.length_append,List.length_cons]
  omega

include hp hl flat in
theorem attained (fit : L ≤ t) :
    Term f t L (BudgetWalk.best (Term f t L)) ∧
      ∀ n, Term f t L n → n ≤ BudgetWalk.best (Term f t L) := by
  obtain ⟨a⟩ := StableCycle.labels f L hp hl
  apply BudgetWalk.best_spec _ ⟨B a (t-L) + 0,a,0,L,Nat.zero_le _,
    noSuffix f L hp hl flat a,fit,rfl⟩ (Fintype.card ↥Ty * (t+1) + K f L)
  rintro _ ⟨z,k,d,hk,_,_,rfl⟩
  have up := StableCycle.ranked f L hp hl flat
  have bd := BudgetWalk.score_le _ _ up (BudgetWalk.end_spec _ _ up z (t-d)).1
  exact Nat.add_le_add (bd.trans (Nat.mul_le_mul_left _ (by omega))) hk

include hp hl flat in
theorem upper (fit : L ≤ t) :
    H f t ≤ max (H f (L-1)) (BudgetWalk.best (Term f t L)) := by
  rw [ChainRate.at_pos f t (hl.trans_le fit)]
  obtain ⟨cs,ch,len⟩ := LiftChains.maximum_attained G
  rw [← len]
  rcases SuffixMaximum.last_visit f t L cs ch with low | ⟨pre,C,ds,rfl,good,stableC,early⟩
  · exact (SuffixMaximum.early_only f t L hp fit cs ch low).trans (le_max_left _ _)
  · obtain ⟨p,eq⟩ := StableCycle.cover f t L hp hl flat stableC
    rw [← eq] at ch ⊢
    obtain ⟨n,term,le⟩ := withLast f t L hp hl flat fit p pre ds ch good early
    exact le.trans (((attained f t L hp hl flat fit).2 n term).trans (le_max_right _ _))

/-! A. Align the last stable class with the start of a least witness. -/
theorem frontExact (p : ↥P) :
    ∃ cs, LiftChains.Chain G (cs ++ [R p]) ∧ cs.length + 1 = B p.val.2 p.val.1 := by
  letI : Nonempty ↥Ty := StableCycle.labels f L hp hl
  have up := StableCycle.ranked f L hp hl flat
  obtain ⟨s,c,walk,le⟩ := (BudgetWalk.end_spec _ _ up p.val.2 p.val.1).1
  obtain ⟨ys,xs,e,len,r⟩ := SuffixMaximum.align W walk (p.val.1-c)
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
  have pw := PositionWalk.pairwise W (StableCycle.adds f L hp hl flat) r
  rw [e,← eq] at pw
  have raw : ((ps ++ [p]).map Subtype.val).Pairwise (PositionWalk.Step W) := by
    simpa only [List.map_append,List.map_cons,List.map_nil] using pw
  rw [List.pairwise_map] at raw
  have model := StableCycle.presents f t L hp hl flat (by omega)
  refine ⟨ps.map R,?_,?_⟩
  · simpa only [List.map_append,List.map_cons,List.map_nil] using
      (StableBudget.presentation_order f t L W P R model (ps ++ [p])).mp raw
  · rw [← eq,List.length_map] at len
    rwa [List.length_map]

include hp hl flat in
theorem termBound {n : ℕ} (term : Term f t L n) : n ≤ H f t := by
  obtain ⟨a,k,d,_,eq,le,rfl⟩ := term
  have w := ((SuffixMaximum.least f L a k d).mp eq).1
  have fit : L ≤ d := by obtain ⟨h,_⟩ := w; omega
  let p : ↥P := ⟨(t-d,a),show (t-d)+L ≤ t by omega⟩
  obtain ⟨ds,tail,low,size⟩ := (atOffset f t L hp hl flat p k d (Nat.sub_add_cancel le)).mpr w
  obtain ⟨pre,front,len⟩ := frontExact f t L hp hl flat p
  change pre.length + 1 = B a (t-d) at len
  have high := (names_layer f T L (StableCycle.named f t L hp hl flat p)).2
  have ch := SuffixMaximum.splice f t L pre ds (R p) front high tail low
  rw [ChainRate.at_pos f t (by omega)]
  apply le_trans _ (LiftChains.le_maximum ch)
  rw [List.length_append,List.length_cons]
  omega

include hp hl flat in
theorem lower (fit : L ≤ t) :
    max (H f (L-1)) (BudgetWalk.best (Term f t L)) ≤ H f t :=
  max_le (SuffixMaximum.early_lower f t L hp fit)
    (termBound f t L hp hl flat (attained f t L hp hl flat fit).1)

include hp hl flat in
theorem exactTail (fit : L ≤ t) :
    H f t = max (H f (L-1)) (BudgetWalk.best (Term f t L)) :=
  le_antisymm (upper f t L hp hl flat fit) (lower f t L hp hl flat fit)

theorem unavailable (a : ↥Ty) (k : ℕ) :
    (¬ ∃ d, m f L a k = some d ∧ d ≤ t) ↔
      m f L a k = none ∨ ∃ d, m f L a k = some d ∧ t < d := by
  cases h : m f L a k <;> simp

include hp hl flat in
theorem atCut :
    H f L = max (H f (L-1)) (BudgetWalk.best (fun n =>
      ∃ (a : ↥Ty) (k : ℕ), k ≤ K f L ∧ m f L a k = some L ∧ B a 0 + k = n)) := by
  have e := funext (fun n => propext (SuffixMaximum.threshold_terms f L n))
  rw [exactTail f L L hp hl flat le_rfl,e]

include hp in
theorem atOne (h : StableCycle.Flat f 1) (ht : 1 ≤ t) :
    BudgetWalk.best (Term f t 1) = BudgetWalk.B (PositionWalk.cost (link f 1)) (t-1) := by
  have e := exactTail f t 1 hp (by decide) h ht
  rw [Nat.sub_self,ChainRate.at_zero,max_eq_right (Nat.zero_le _)] at e
  exact e.symm.trans (StableCycle.exact_budget f t hp h ht).2

end Scores

/-! B. The zero convention never constructs a depth-zero positive operator. -/
noncomputable def height (n : ℕ) : ℕ :=
  if h : 0 < n then JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨n⟩ h)) else 0

theorem origin : height f 0 = 0 ∧ H f 0 = 0 :=
  ⟨by simp [height],ChainRate.at_zero f⟩

include hp in
theorem heightEq : height f = H f := by
  funext n
  by_cases h : 0 < n
  · rw [height,dif_pos h]
    exact (JordanHeight.actual f hp ⟨n⟩ h).1
  · have hn : n = 0 := by omega
    rw [hn,(origin f).1,(origin f).2]

include hp hl flat in
theorem indexTail (fit : L ≤ t) :
    JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ (hl.trans_le fit))) =
      max (height f (L-1)) (BudgetWalk.best (Term f t L)) := by
  rw [heightEq f hp]
  exact (JordanHeight.actual f hp ⟨t⟩ (hl.trans_le fit)).1.trans
    (exactTail f t L hp hl flat fit)

/-! C. Independent transfer of bounded-count periodicity. -/
include hp in
theorem indexPeriod (cap : ∃ b, ∀ j, 1 ≤ j → CriticalSequence.c f j ≤ b) :
    ∃ N P J : ℕ, 1 ≤ N ∧ 1 ≤ P ∧
      (∀ n ≥ N, height f (n+P) = height f n + J) ∧
      (J:ℝ)/P = sInf ((fun n : ℕ => (height f n:ℝ)/n) '' Set.Ici 1) ∧
      Tendsto (fun n : ℕ => (height f n:ℝ)/n) atTop (𝓝 ((J:ℝ)/P)) := by
  rw [heightEq f hp]
  obtain ⟨N,P,J,hn,hp',law,rate,lim⟩ := ChainPeriod.chain_period f hp cap
  exact ⟨N,P,J,hn,hp',law,rate,by rw [rate]; exact lim⟩

end P2A.LaterTail
