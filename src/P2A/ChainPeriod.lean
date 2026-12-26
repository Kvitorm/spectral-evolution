import P2A.SuffixMaximum
import P2A.TailTranslation
import P2A.EndpointRates
import P2A.OptimalCycle

/-! # Eventual translation of stack chain height

Use the same first stable threshold throughout. Missing suffix delays are not
scores. The final ratio is identified directly from the shift, also at zero.
-/

namespace P2A.ChainPeriod
open P2A.Core P2A.Cascade P2A.CriticalLift P2A.StableLinkOrder
open P2A.BudgetWalk P2A.CycleRemoval P2A.EndpointRates P2A.FastRecurrence
open P2A.ChainRate (H)
open P2A.StableRemainder (K)
open Filter
open scoped Classical Topology

universe u v

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t L b : ℕ) (hp : 0 < CriticalSequence.R f) (st : StableCounts.Stable f L b)

local notation "Ty" => (StableTypes.family f (Depth.mk L) L)
local notation "costs" => (PositionWalk.cost (link f L))
local notation "Ix" => (Fin (K f L + 1))

/-- Keep the least delay exactly, including the missing value. -/
noncomputable def delay (a : ↥Ty) (k : Ix) : Option ℕ :=
  SuffixMaximum.m f L a k.val

def Available (a : ↥Ty) (k : Ix) : Prop :=
  ∃ d, delay f L a k = some d ∧ d ≤ t

theorem missing (a : ↥Ty) (k : Ix) :
    delay f L a k = none ↔ ∀ d, ¬ SuffixMaximum.Witness f L a k.val d :=
  SuffixMaximum.missing f L a k.val

theorem absent (a : ↥Ty) (k : Ix) (h : delay f L a k = none) :
    ¬ Available f t L a k :=
  SuffixMaximum.absent f t L a k.val h

theorem finite_delay (a : ↥Ty) (k : Ix) {d : ℕ} (eq : delay f L a k = some d) :
    Available f t L a k ↔ d ≤ t := by
  unfold Available
  simp [eq]

include hp st in
theorem base (a : ↥Ty) : delay f L a 0 = some L :=
  SuffixMaximum.at_zero f L b hp st a

/-- The upper endpoint K is included. There is no default when no depth fits. -/
theorem scores (n : ℕ) :
    SuffixMaximum.Term f t L n ↔
      ∃ (a : ↥Ty) (k : Ix) (d : ℕ), delay f L a k = some d ∧ d ≤ t ∧
        n = Ba costs a (t-d) + k.val := by
  constructor
  · rintro ⟨a,k,d,le,eq,fit,h⟩
    exact ⟨a,⟨k,Nat.lt_succ_of_le le⟩,d,eq,fit,h.symm⟩
  · rintro ⟨a,k,d,eq,fit,h⟩
    exact ⟨a,k.val,d,Nat.le_of_lt_succ k.isLt,eq,fit,h.symm⟩

include hp st in
theorem term_bound {a : ↥Ty} {k : Ix} {d : ℕ}
    (eq : delay f L a k = some d) (fit : d ≤ t) :
    Ba costs a (t-d) + k.val ≤ H f t :=
  SuffixMaximum.lower f t L b hp st ((scores f t L _).mpr ⟨a,k,d,eq,fit,rfl⟩)

include hp st in
theorem inner_max (fit : L ≤ t) :
    ∃ (a : ↥Ty) (k : Ix) (d : ℕ), delay f L a k = some d ∧ d ≤ t ∧
      H f t = max (H f (L-1)) (Ba costs a (t-d) + k.val) := by
  obtain ⟨hit,top⟩ := SuffixMaximum.inner f t L b hp st fit
  obtain ⟨a,k,d,eq,le,score⟩ := (scores f t L _).mp hit
  refine ⟨a,k,d,eq,le,le_antisymm ?_ (max_le
    (SuffixMaximum.early_lower f t L hp fit) (term_bound f t L b hp st eq le))⟩
  rcases SuffixMaximum.upper f t L b hp st fit with left | ⟨n,term,bound⟩
  · exact left.trans (le_max_left _ _)
  · exact (bound.trans (top n term)).trans (score.trans_le (le_max_right _ _))

include hp st in
theorem tail :
    TailTranslation.Tail (Ba costs) (delay f L) L (H f (L-1)) (H f) := by
  refine ⟨base f L b hp st,?_⟩
  intro n fit
  refine ⟨SuffixMaximum.early_lower f n L hp fit,
    fun _ _ _ eq le => term_bound f n L b hp st eq le,?_⟩
  obtain ⟨a,k,d,eq,le,h⟩ := inner_max f n L b hp st fit
  rcases le_total (H f (L-1)) (Ba costs a (n-d) + k.val) with hle | hge
  · exact Or.inr ⟨a,k,d,eq,le,h.trans (max_eq_right hle)⟩
  · exact Or.inl (h.trans (max_eq_left hge))

include hp st in
theorem empty_suffix (fit : L ≤ t) (zero : K f L = 0) :
    H f t = B costs (t-L) ∧ ∀ (a : ↥Ty) (k : Ix), k.val = 0 ∧ delay f L a k = some L := by
  refine ⟨SuffixMaximum.zero_capacity f t L b hp st fit zero,?_⟩
  intro a k
  have bound := k.isLt
  have eq : k = 0 := Fin.ext (show k.val = 0 by omega)
  subst k
  exact ⟨rfl,base f L b hp st a⟩

/-! ## A. Choose one reduced rate and certify its attaining base -/

section Graph
variable {V : Type v} [Fintype V] {w : V → V → Option ℕ}
  {rank : V → Fin (Fintype.card V)} {z : V} {p q : ℕ}

/-- A reduced optimum, carrying both the selected simple cycle and the
comparison against arbitrary closed walks. -/
def Optimum (w : V → V → Option ℕ) (z : V) (p q : ℕ) : Prop :=
  0 < p ∧ p ≤ Fintype.card V ∧ 0 < q ∧ Nat.Coprime p q ∧
    (∃ d r, Simple w z d r ∧ 0 < d ∧ 0 < r ∧ q*r = p*d ∧
      ∀ a c k, Simple w a c k → d*k ≤ r*c) ∧
    ∀ a c k, Walk w a a c (k+1) → q*k ≤ p*c

theorem choose_rate (up : Ranked w rank) (has : ∃ a d r, Simple w a d r) :
    ∃ a p q, Optimum w a p q := by
  obtain ⟨a,d,r,cyc⟩ := has
  letI : Nonempty V := ⟨a⟩
  obtain ⟨y,u,k,num,den,h,hk,hu,best,hn,cap,hd,cop,eq,closed,_⟩ :=
    OptimalCycle.cyclic w rank up ⟨a,d,r,cyc⟩
  exact ⟨y,num,den,hn,cap,hd,cop,⟨u,k,h,hu,hk,eq,best⟩,closed⟩

theorem compare_cycles (opt : Optimum w z p q) : Comparison w p q := by
  obtain ⟨d,r,_,hd,_,eq,best⟩ := opt.2.2.2.2.1
  intro a c k h
  have le : d*(q*k) ≤ d*(p*c) := calc
    d*(q*k) = q*(d*k) := by ring
    _ ≤ q*(r*c) := Nat.mul_le_mul_left q (best a c k h)
    _ = q*r*c := by ring
    _ = d*(p*c) := by rw [eq]; ring
  exact Nat.le_of_mul_le_mul_left le hd

theorem attainment (opt : Optimum w z p q) : Attains w p q z := by
  obtain ⟨d,r,h,_,_,eq,_⟩ := opt.2.2.2.2.1
  exact ⟨d,r,h,eq⟩

theorem reduced_cycle (up : Ranked w rank) (has : ∃ a d r, Simple w a d r) :
    ∃ a p q, Optimum w a p q ∧ Comparison w p q ∧ Attains w p q a := by
  obtain ⟨a,num,den,opt⟩ := choose_rate up has
  exact ⟨a,num,den,opt,compare_cycles opt,attainment opt⟩

/-! ## B. Uniform fast control, strict slow rates and the maximum shift -/

theorem endpoint_bounds (up : Ranked w rank) (opt : Optimum w z p q) :
    z ∈ fastSet w p q ∧
    (∃ N R, Bounded (fastSet w p q) (residual p q (Ba w)) N R) ∧
    Slow (fastSet w p q) p q (Ba w) :=
  ⟨base_fast (attainment opt), EndpointRates.bounded up (compare_cycles opt),
    slow_rates up opt.1 (compare_cycles opt)⟩

variable {size start early : ℕ} {m : V → Fin (size+1) → Option ℕ} {h : ℕ → ℕ}

theorem wins (up : Ranked w rank) (opt : Optimum w z p q)
    (rep : TailTranslation.Tail (Ba w) m start early h) :
    ∃ N ≥ start, ∀ n ≥ N, ∃ a ∈ fastSet w p q, ∃ k d,
      m a k = some d ∧ d ≤ n ∧ h n = Ba w a (n-d) + k.val := by
  obtain ⟨hz,⟨_,_,bd⟩,slow⟩ := endpoint_bounds up opt
  exact TailTranslation.fast_max rep ⟨z,hz⟩ opt.1 bd slow

/-- The shift is integral and positive on the cyclic branch. -/
def Shift (h : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∃ N P J : ℕ, 0 < N ∧ 0 < P ∧ 0 < J ∧ q ∣ P ∧ J = p*P/q ∧ q*J = p*P ∧
    (J:ℝ)/P = (p:ℝ)/q ∧ ∀ n ≥ N, h (n+P) = h n + J

theorem shift_for (up : Ranked w rank) (opt : Optimum w z p q)
    (rep : TailTranslation.Tail (Ba w) m start early h) : Shift h p q := by
  obtain ⟨hz,⟨_,_,bd⟩,slow⟩ := endpoint_bounds up opt
  obtain ⟨_,pos,width⟩ := finite_width w
  obtain ⟨N,P,J,hn,per,dvd,formula,eq,ratio,law⟩ :=
    TailTranslation.budget_period up width pos ⟨z,hz⟩ opt.1 opt.2.2.1
      opt.2.2.2.1 bd slow rep
  have jump : 0 < J := by
    have positive : 0 < q*J := by rw [eq]; exact Nat.mul_pos opt.1 per
    by_contra bad
    rw [show J = 0 by omega,Nat.mul_zero] at positive
    exact (lt_irrefl _) positive
  exact ⟨N,P,J,hn,per,jump,dvd,formula,eq,ratio,law⟩

theorem cyclic_tail (up : Ranked w rank) (has : ∃ a d r, Simple w a d r)
    (rep : TailTranslation.Tail (Ba w) m start early h) :
    ∃ a p q, Optimum w a p q ∧ Shift h p q ∧
      ∃ N ≥ start, ∀ n ≥ N, ∃ y ∈ fastSet w p q, ∃ k d,
        m y k = some d ∧ d ≤ n ∧ h n = Ba w y (n-d) + k.val := by
  obtain ⟨a,num,den,opt,_,_⟩ := reduced_cycle up has
  exact ⟨a,num,den,opt,shift_for up opt rep,wins up opt rep⟩

/-! ## C. Endpointwise stabilization -/

theorem endpoint_cap (up : Ranked w rank) (acyc : ∀ a d r, ¬ Simple w a d r)
    (a : V) (n : ℕ) : 1 ≤ Ba w a n ∧ Ba w a n ≤ Fintype.card V := by
  obtain ⟨_,_,walk,_⟩ := (end_spec w rank up a n).1
  exact ⟨(end_laws w rank up a n).1,acyclic_visits w acyc walk⟩

theorem endpoint_stable (up : Ranked w rank) (acyc : ∀ a d r, ¬ Simple w a d r)
    (a : V) : ∃ T, ∀ n ≥ T, Ba w a n = Ba w a T := by
  let reached := fun x => ∃ n, Ba w a n = x
  have cap : ∀ x, reached x → x ≤ Fintype.card V := by
    rintro _ ⟨n,rfl⟩
    exact (endpoint_cap up acyc a n).2
  obtain ⟨⟨T,eq⟩,top⟩ := best_spec reached ⟨_,0,rfl⟩ (Fintype.card V) cap
  refine ⟨T,fun n hn => le_antisymm ?_ ((end_laws w rank up a T).2 n hn)⟩
  exact (top _ ⟨n,rfl⟩).trans eq.symm.le

theorem acyclic_tail (up : Ranked w rank) (acyc : ∀ a d r, ¬ Simple w a d r)
    (rep : TailTranslation.Tail (Ba w) m start early h) :
    ∃ N x, 0 < N ∧ (∀ n ≥ N, h n = x) ∧ ∀ n ≥ N, h (n+1) = h n + 0 := by
  apply TailTranslation.stabilizes rep
  intro a
  obtain ⟨T,eq⟩ := endpoint_stable up acyc a
  exact ⟨T,Ba w a T,eq⟩

end Graph

/-! ## D. Both shifts give the actual limiting chain slope -/

def Law (h : ℕ → ℕ) (N P J : ℕ) : Prop :=
  0 < N ∧ 0 < P ∧ ∀ n ≥ N, h (n+P) = h n + J

section Limits
variable {h : ℕ → ℕ} {N P J : ℕ}

theorem iterate (law : Law h N P J) (n : ℕ) (hn : N ≤ n) (k : ℕ) :
    h (n+k*P) = h n + k*J := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,law.2.2 (n+k*P) (by omega),ih,Nat.succ_mul,Nat.add_assoc]

/-- Exactly the same residual occurs among the first P translated indices. -/
theorem representative (law : Law h N P J) (n : ℕ) (hn : N ≤ n) :
    ∃ i, N ≤ i ∧ i < N+P ∧
      (P:ℝ)*h n - (J:ℝ)*n = (P:ℝ)*h i - (J:ℝ)*i := by
  let i := N + (n-N)%P
  let k := (n-N)/P
  have lo : N ≤ i := Nat.le_add_right _ _
  have hi : i < N+P := Nat.add_lt_add_left (Nat.mod_lt _ law.2.1) _
  have eq : i+k*P = n := by
    dsimp [i,k]
    rw [Nat.mul_comm, Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hn]
  refine ⟨i,lo,hi,?_⟩
  conv_lhs => rw [← eq,iterate law i lo k]
  push_cast
  ring

theorem slope_of_law (law : Law h N P J) (mono : Monotone h) :
    Tendsto (fun n : ℕ => (h n:ℝ)/n) atTop (𝓝 ((J:ℝ)/P)) := by
  let C := (P:ℝ)*h (N+P) + (J:ℝ)*((N+P : ℕ):ℝ)
  apply OptimalCycle.slope (L := N) (C := C) law.2.1
  intro n hn
  obtain ⟨i,_,hi,eq⟩ := representative law n hn
  rw [eq]
  have a : (P:ℝ)*h i ≤ (P:ℝ)*h (N+P) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast mono hi.le) (by positivity)
  have b : (J:ℝ)*i ≤ (J:ℝ)*((N+P : ℕ):ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) (by positivity)
  have x : 0 ≤ (P:ℝ)*h i := by positivity
  have y : 0 ≤ (J:ℝ)*i := by positivity
  unfold C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ratio_unique {M Q I : ℕ} (mono : Monotone h) (one : Law h N P J)
    (two : Law h M Q I) : (J:ℝ)/P = (I:ℝ)/Q :=
  tendsto_nhds_unique (slope_of_law one mono) (slope_of_law two mono)

end Limits

noncomputable def gamma : ℝ :=
  sInf ((fun n : ℕ => (H f n:ℝ)/n) '' Set.Ici 1)

include hp in
theorem ratio {N P J : ℕ} (law : Law (H f) N P J) : (J:ℝ)/P = gamma f :=
  tendsto_nhds_unique (slope_of_law law (ChainRate.monotone f hp)) (ChainRate.rate f hp)

include hp st in
theorem both :
    ((∀ a d r, ¬ Simple costs a d r) ∧
      ∃ N, Law (H f) N 1 0 ∧ ∀ n ≥ N, H f n = H f N) ∨
    ∃ a p q, Optimum costs a p q ∧ Shift (H f) p q := by
  have up := (StableBudget.graph f L b hp st).2
  have rep := tail f L b hp st
  by_cases has : ∃ a d r, Simple costs a d r
  · obtain ⟨a,p,q,opt,shift,_⟩ := cyclic_tail up has rep
    exact Or.inr ⟨a,p,q,opt,shift⟩
  · have acyc : ∀ a d r, ¬ Simple costs a d r := fun a d r h => has ⟨a,d,r,h⟩
    obtain ⟨N,_,pos,eq,law⟩ := acyclic_tail up acyc rep
    exact Or.inl ⟨acyc,N,⟨pos,by decide,law⟩,
      fun n hn => (eq n hn).trans (eq N le_rfl).symm⟩

def Conclusion : Prop :=
  ∃ N P J : ℕ, Law (H f) N P J ∧ (J:ℝ)/P = gamma f ∧
    Tendsto (fun n : ℕ => (H f n:ℝ)/n) atTop (𝓝 ((J:ℝ)/P))

include hp in
theorem finish {N P J : ℕ} (law : Law (H f) N P J) : Conclusion f :=
  ⟨N,P,J,law,ratio f hp law,slope_of_law law (ChainRate.monotone f hp)⟩

include hp st in
theorem period_at : Conclusion f := by
  rcases both f L b hp st with ⟨_,N,law,_⟩ | ⟨_,_,_,_,N,P,J,hn,hp',_,_,_,_,_,shift⟩
  · exact finish f hp law
  · exact finish f hp (N := N) (P := P) (J := J) ⟨hn,hp',shift⟩

/-! ## E. Discharge the first threshold from bounded layer counts -/

def Capped : Prop := ∃ B, ∀ j, 1 ≤ j → CriticalSequence.c f j ≤ B

include hp in
theorem first (cap : Capped f) :
    ∃ j c, StableCounts.Stable f j c ∧
      ∀ i a, 1 ≤ i → (∀ n, i ≤ n → CriticalSequence.c f n = a) → j ≤ i ∧ c = a := by
  obtain ⟨j,c,cert⟩ := StableCounts.from_sequence f hp cap
  exact ⟨j,c,cert,cert.1.2.2.2⟩

include hp in
theorem from_counts (cap : Capped f) : Conclusion f := by
  obtain ⟨j,c,cert,_⟩ := first f hp cap
  exact period_at f j c hp cert

include hp in
theorem from_layers (cap : ∃ bound, ∀ (d : Depth) (j : Layer d),
    StableCounts.stackCount f d j ≤ bound) : Conclusion f := by
  obtain ⟨bound,le⟩ := cap
  exact from_counts f hp ⟨bound,(StableCounts.bound_iff f hp bound).mp le⟩

/- Period at chain height. There is no Jordan premise or conclusion. -/
include hp in
theorem chain_period (cap : ∃ bound, ∀ j, 1 ≤ j → CriticalSequence.c f j ≤ bound) :
    ∃ N P J : ℕ, 1 ≤ N ∧ 1 ≤ P ∧
      (∀ n ≥ N, H f (n+P) = H f n + J) ∧ (J:ℝ)/P = gamma f ∧
      Tendsto (fun n : ℕ => (H f n:ℝ)/n) atTop (𝓝 (gamma f)) := by
  obtain ⟨N,P,J,⟨hn,per,law⟩,eq,lim⟩ := from_counts f hp cap
  exact ⟨N,P,J,hn,per,law,eq,eq ▸ lim⟩

end P2A.ChainPeriod
