import P2A.LaterTail

/-! A Jordan-height client for every specified positive flat cut.
No earliest-cut hypothesis enters the score. -/
namespace P2A.StablePeriodReview
open P2A.Core P2A.CriticalLift P2A.StableLinkOrder
open P2A.CriticalSequence (c)
open P2A.LaterTail (height)
open Filter
open scoped Classical Topology Matrix.Norms.Operator P2A.TopTransport

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L) (flat : StableCycle.Flat f L)

noncomputable def score (t : ℕ) : ℕ :=
  max (height f (L-1)) (BudgetWalk.best (SuffixMaximum.Term f t L))

include hp flat in
theorem ceiling (j : ℕ) (hj : 1 ≤ j) : c f j ≤ c f L := by
  rcases le_total L j with le | le
  · exact (flat j le).le
  · have step : ∀ n ≥ j, c f j ≤ c f n := by
      intro n h
      induction n, h using Nat.le_induction with
      | base => exact le_rfl
      | succ n h ih => exact ih.trans (CriticalSequence.bounds f hp n (hj.trans h)).2
    exact step L le

include hp hl flat in
theorem atDepth (t : ℕ) (ht : L ≤ t) :
    JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ (hl.trans_le ht))) =
      score f L t ∧ height f t = score f L t := by
  have eq := LaterTail.indexTail f t L hp hl flat ht
  refine ⟨eq,?_⟩
  rw [height,dif_pos (hl.trans_le ht)]
  exact eq

include hp in
theorem bounded (cap : ∃ b, ∀ j, 1 ≤ j → c f j ≤ b) :
    ∃ N P J : ℕ, ChainPeriod.Law (height f) N P J ∧
      (J:ℝ)/P = ChainPeriod.gamma f ∧
      Tendsto (fun n : ℕ => (height f n:ℝ)/n) atTop (𝓝 ((J:ℝ)/P)) := by
  obtain ⟨N,P,J,n,p,shift,eq,lim⟩ := LaterTail.indexPeriod f hp cap
  rw [LaterTail.heightEq f hp] at eq
  exact ⟨N,P,J,⟨n,p,shift⟩,eq,lim⟩

include hp hl flat in
theorem combined :
    (∀ j, 1 ≤ j → c f j ≤ c f L) ∧
    (∀ t, L ≤ t → height f t = score f L t) ∧
    ∃ N P J : ℕ, L ≤ N ∧ ChainPeriod.Law (height f) N P J ∧
      ChainPeriod.Law (score f L) N P J ∧ (J:ℝ)/P = ChainPeriod.gamma f ∧
      Tendsto (fun n : ℕ => (height f n:ℝ)/n) atTop (𝓝 ((J:ℝ)/P)) := by
  have cap := ceiling f L hp flat
  have eq : ∀ t, L ≤ t → height f t = score f L t :=
    fun t ht => (atDepth f L hp hl flat t ht).2
  obtain ⟨N,P,J,⟨hn,per,law⟩,rate,lim⟩ := bounded f hp ⟨_,cap⟩
  have late : ChainPeriod.Law (height f) (max N L) P J :=
    ⟨by omega,per,fun n h => law n (by omega)⟩
  refine ⟨cap,eq,max N L,P,J,le_max_right _ _,late,⟨late.1,per,?_⟩,rate,lim⟩
  intro n h
  rw [← eq (n+P) (by omega),← eq n (by omega)]
  exact late.2.2 n h

/-! A. Use the graph at the supplied cut, not the cut selected inside
the independent period-existence proof. -/
local notation "costs" => (PositionWalk.cost (link f L))

theorem reduceJump {p q P J : ℕ} (pp : 0 < p) (pq : 0 < q) (per : 0 < P)
    (cop : Nat.Coprime p q) (eq : (J:ℝ)/P = (p:ℝ)/q) :
    0 < J ∧ q ∣ P ∧ J = p*P/q := by
  have pR : (0:ℝ) < P := by exact_mod_cast per
  have qR : (0:ℝ) < q := by exact_mod_cast pq
  have cross := (div_eq_div_iff pR.ne' qR.ne').mp eq
  have natEq : J*q = p*P := by exact_mod_cast cross
  have pos : 0 < J*q := natEq.symm ▸ Nat.mul_pos pp per
  have dvd : q ∣ p*P := ⟨J,natEq.symm.trans (Nat.mul_comm _ _)⟩
  have pj : 0 < J := by
    by_contra bad
    rw [show J = 0 by omega,Nat.zero_mul] at pos
    omega
  refine ⟨pj,cop.symm.dvd_of_dvd_mul_left dvd,?_⟩
  rw [← natEq,Nat.mul_div_cancel _ pq]

include hp hl flat in
theorem graphLaw :
    ((∀ z d r, ¬ CycleRemoval.Simple costs z d r) ∧
      ∃ N, L ≤ N ∧ ChainPeriod.Law (height f) N 1 0 ∧
        (∀ n ≥ N, height f n = height f N) ∧ ChainPeriod.gamma f = 0 ∧
        Tendsto (fun n : ℕ => (height f n:ℝ)/n) atTop (𝓝 0)) ∨
    (∃ z d r p q, StableCycle.Selected f L z d r p q ∧
      z ∈ EndpointRates.fastSet costs p q ∧
      FastRecurrence.Translation (EndpointRates.fastSet costs p q) p q (BudgetWalk.Ba costs) ∧
      (p:ℝ)/q = 1/((d:ℝ)/r) ∧ ChainPeriod.gamma f = (p:ℝ)/q ∧
      Tendsto (fun n : ℕ => (height f n:ℝ)/n) atTop (𝓝 ((p:ℝ)/q)) ∧
      ∃ N P J : ℕ, L ≤ N ∧ ChainPeriod.Law (height f) N P J ∧
        ChainPeriod.Law (score f L) N P J ∧ (J:ℝ)/P = (p:ℝ)/q ∧
        0 < J ∧ q ∣ P ∧ J = p*P/q) := by
  rcases StableCycle.cases_at f L hp hl flat with
    ⟨no,N,fit,steady⟩ | ⟨z,d,r,p,q,sel,g,fast,tr⟩
  · have law : ChainPeriod.Law (ChainRate.H f) N 1 0 := by
      refine ⟨hl.trans_le fit,by decide,?_⟩
      intro n hn
      rw [steady (n+1) (by omega),steady n hn,Nat.add_zero]
    have zero := (ChainPeriod.ratio f hp law).symm
    have lim := ChainPeriod.slope_of_law law (ChainRate.monotone f hp)
    rw [LaterTail.heightEq f hp]
    exact Or.inl ⟨no,N,fit,law,steady,by simpa using zero,by simpa using lim⟩
  · obtain ⟨_,_,N,P,J,fit,law,translated,rate,lim⟩ := combined f L hp hl flat
    have limit : Tendsto (fun n : ℕ => (height f n:ℝ)/n) atTop (𝓝 ((p:ℝ)/q)) := by
      rw [LaterTail.heightEq f hp]
      exact g.2
    have eq := tendsto_nhds_unique lim limit
    have inverse := (StableCycle.minimum_mean f L sel).2.1
    refine Or.inr ⟨z,d,r,p,q,sel,fast,tr,inverse,rate.symm.trans eq,limit,N,P,J,fit,
      law,translated,eq,?_⟩
    obtain ⟨_,_,_,_,pp,_,pq,cop,_⟩ := sel
    exact reduceJump pp pq law.2.1 cop eq

/-! B. Compare values, without transporting endpoint labels or costs. -/
include hp hl flat in
theorem adjacent (n : ℕ) (hn : L+1 ≤ n) :
    score f L n = score f (L+1) n ∧ score f (L+1) n = height f n := by
  have next := StableCycle.later f L flat (L+1) (by omega)
  have e := (atDepth f (L+1) hp (by omega) next n hn).2
  exact ⟨(atDepth f L hp hl flat n (by omega)).2.symm.trans e,e.symm⟩

include hp hl flat in
theorem adjacentShift :
    ∃ N P J : ℕ, L+1 ≤ N ∧ ChainPeriod.Law (height f) N P J ∧
      ChainPeriod.Law (score f L) N P J ∧ ChainPeriod.Law (score f (L+1)) N P J ∧
      (J:ℝ)/P = ChainPeriod.gamma f := by
  obtain ⟨_,_,N,P,J,_,law,left,rate,_⟩ := combined f L hp hl flat
  let M := max N (L+1)
  have fit : L+1 ≤ M := le_max_right _ _
  have le : N ≤ M := le_max_left _ _
  have pos := law.1.trans_le le
  refine ⟨M,P,J,fit,⟨pos,law.2.1,fun n h => law.2.2 n (le.trans h)⟩,
    ⟨pos,law.2.1,fun n h => left.2.2 n (le.trans h)⟩,⟨pos,law.2.1,?_⟩,rate⟩
  intro n hn
  rw [(adjacent f L hp hl flat (n+P) (by omega)).2,
    (adjacent f L hp hl flat n (fit.trans hn)).2]
  exact law.2.2 n (le.trans hn)

include hp in
theorem atOne (h : StableCycle.Flat f 1) (n : ℕ) (hn : 1 ≤ n) :
    height f 0 = 0 ∧ height f n = score f 1 n ∧
    score f 1 n = BudgetWalk.B (PositionWalk.cost (link f 1)) (n-1) ∧
    (2 ≤ n → score f 2 n = BudgetWalk.B (PositionWalk.cost (link f 1)) (n-1)) := by
  have zero := (LaterTail.origin f).1
  have e : score f 1 n = BudgetWalk.B (PositionWalk.cost (link f 1)) (n-1) := by
    rw [score,Nat.sub_self,zero,max_eq_right (Nat.zero_le _)]
    exact LaterTail.atOne f n hp h hn
  exact ⟨zero,(atDepth f 1 hp (by decide) h n hn).2,e,
    fun fit => (adjacent f 1 hp (by decide) h n fit).1.symm.trans e⟩

end P2A.StablePeriodReview
