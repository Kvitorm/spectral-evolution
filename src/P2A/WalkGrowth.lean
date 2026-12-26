import P2A.LiftChains
import P2A.ComponentPerron

/-! Free-endpoint walk counts from the critical chain length. -/
noncomputable section
namespace P2A.WalkGrowth
open Core CriticalLift LiftChains PeriodSupport LiftReach
open scoped Classical Matrix.Norms.Operator

/-- Index zero requires bounded partial sums. Higher indices also retain
a pointwise bound one degree lower. -/
def Bound (k : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ,
    a n ≤ b * (n+1 : ℝ)^(k-1) ∧
    ∑ i ∈ Finset.range n, a i ≤ b * (n+1 : ℝ)^k

theorem sum_bound {ι : Type*} [Fintype ι] {k : ℕ}
    (a : ι → ℕ → ℝ) (h : ∀ j, Bound k (a j)) :
    Bound k (fun n => ∑ j, a j n) := by
  unfold Bound at h
  choose b pos est using h
  refine ⟨∑ j, b j, Finset.sum_nonneg (fun j _ => pos j), fun n => ?_⟩
  rw [Finset.sum_comm (s := Finset.range n), Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun j _ => (est j n).1, Finset.sum_le_sum fun j _ => (est j n).2⟩

theorem comparison {k : ℕ} {a b : ℕ → ℝ} (h : Bound k a)
    (d : ℝ) (hd : 0 ≤ d) (step : ∀ n, b n ≤ d*a n) : Bound k b := by
  obtain ⟨C,hC,e⟩ := h
  refine ⟨d*C,mul_nonneg hd hC,fun n => ?_⟩
  rw [mul_assoc d C,mul_assoc d C]
  refine ⟨(step n).trans (mul_le_mul_of_nonneg_left (e n).1 hd), ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (e n).2 hd)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => step i

/-- Passing through a component whose radius ratio is q. -/
theorem scalar {k : ℕ} {a b : ℕ → ℝ} {q : ℝ} (nn : ∀ n, 0 ≤ a n)
    (hq : 0 ≤ q) (step : ∀ n, a (n+1) = q*a n + b n) (h : Bound k b) :
    (q < 1 → Bound k a) ∧ (q = 1 → Bound (k+1) a) := by
  obtain ⟨D,hD,e⟩ := h
  have h0 := nn 0
  have telescope (n : ℕ) :
      a n + (1-q)*(∑ i ∈ Finset.range n, a i) = a 0 + ∑ i ∈ Finset.range n, b i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step,Finset.sum_range_succ,Finset.sum_range_succ]
      linarith
  have both (n : ℕ) :
      a n + (1-q)*(∑ i ∈ Finset.range n, a i) ≤ (a 0+D)*(n+1 : ℝ)^k := by
    rw [telescope,add_mul]
    exact add_le_add (le_mul_of_one_le_right h0 (one_le_pow₀ (by simp))) (e n).2
  constructor
  · intro lt
    let C := (a 0+D)/(1-q)
    have hp := sub_pos.mpr lt
    have hc : 0 ≤ C := div_nonneg (add_nonneg h0 hD) hp.le
    have eq : (1-q)*C = a 0+D := mul_div_cancel₀ _ hp.ne'
    have run (n : ℕ) : a n ≤ C*(n+1 : ℝ)^(k-1) := by
      induction n with
      | zero =>
        rw [Nat.cast_zero,zero_add,one_pow,mul_one]
        linarith [mul_nonneg hq hc]
      | succ n ih =>
        rw [step,Nat.cast_succ]
        calc
          _ ≤ q*(C*(n+1 : ℝ)^(k-1)) + D*(n+1 : ℝ)^(k-1) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hq) (e n).1
          _ = (q*C+D)*(n+1 : ℝ)^(k-1) := by ring
          _ ≤ C*(n+1 : ℝ)^(k-1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) _) hc
    refine ⟨C,hc,fun n => ⟨run n,?_⟩⟩
    apply le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,eq]
    linarith [both n,nn n]
  · rintro rfl
    have bd (n : ℕ) : a n ≤ (a 0+D)*(n+1 : ℝ)^k := by simpa using both n
    have hC := add_nonneg h0 hD
    refine ⟨a 0+D,hC,fun n => ⟨bd n,?_⟩⟩
    calc
      _ ≤ ∑ _i ∈ Finset.range n, (a 0+D)*(n+1 : ℝ)^k := by
        apply Finset.sum_le_sum
        intro i mi
        have le : (i : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_range.mp mi).le
        exact (bd i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) hC)
      _ = (n : ℝ)*((a 0+D)*(n+1 : ℝ)^k) := by simp
      _ ≤ (n+1 : ℝ)*((a 0+D)*(n+1 : ℝ)^k) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC (by positivity))
      _ = _ := by rw [pow_succ]; ring

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E)

/-- Row totals divided by the exponential factor. -/
def X (i : V) (n : ℕ) : ℝ := (∑ j, ((G.adj ^ n) i j : ℝ)) / rho G ^ n

theorem initial (i : V) : X G i 0 = 1 := by simp [X,Matrix.one_apply]

theorem nonneg (p : 0 < rho G) (i : V) (n : ℕ) : 0 ≤ X G i n := by
  unfold X
  positivity

theorem advance (p : 0 < rho G) (i : V) (n : ℕ) :
    rho G * X G i (n+1) = ∑ j, (G.adj i j : ℝ)*X G j n := by
  unfold X
  rw [pow_succ' G.adj]
  simp only [Matrix.mul_apply,Nat.cast_sum,Nat.cast_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← mul_div_assoc]
  rw [← Finset.sum_div,pow_succ]
  field_simp

theorem left {S : Set V} (sc : G.isSCC S) :
    ∃ w : S → ℝ, (∀ i, 0 < w i) ∧ ∀ j : S,
      (∑ i : S, w i * (G.adj i.val j.val : ℝ)) = inside G S * w j := by
  by_cases cy : G.cyclic S
  · obtain ⟨ne,reach⟩ := InternalWalks.cyclic_inputs G cy
    letI : Nonempty S := ne
    obtain ⟨_,_,_,w,_,hw,_,eig⟩ := Positive.positive_eigenvectors (G.induced S).adj reach
    rw [InternalWalks.adj_submatrix] at eig
    exact ⟨w,hw,fun j => congrFun eig j⟩
  obtain ⟨mat,rad⟩ := BlockComparison.acyclic_zero sc cy
  refine ⟨fun _ => 1,fun _ => one_pos,fun j => ?_⟩
  have z (i : S) : G.adj i.val j.val = 0 := congrFun (congrFun mat i) j
  rw [inside,rad,ENNReal.toReal_zero]
  simp [z]

def outflow (S : Set V) (w : S → ℝ) (n : ℕ) : ℝ :=
  ∑ i : S, ∑ j : V, if j ∈ S then 0 else
    (w i * (G.adj i.val j : ℝ) / rho G) * X G j n

theorem weighted (p : 0 < rho G) (S : Set V) (w : S → ℝ)
    (eig : ∀ j : S, (∑ i : S, w i * (G.adj i.val j.val : ℝ)) = inside G S * w j)
    (n : ℕ) :
    (∑ i : S, w i * X G i.val (n+1)) =
      inside G S / rho G * (∑ i : S, w i * X G i.val n) + outflow G S w n := by
  let f (i : S) (j : V) := (w i * (G.adj i.val j : ℝ) / rho G)*X G j n
  have part (i : S) : w i * X G i.val (n+1) =
      (∑ j : S, f i j.val) + ∑ j : V, if j ∈ S then 0 else f i j := by
    have inn : ∑ j : S, f i j.val = ∑ j : V, if j ∈ S then f i j else 0 := by
      symm
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) (f i)
    rw [inn,← Finset.sum_add_distrib]
    calc
      _ = (w i / rho G) * (rho G * X G i.val (n+1)) := by field_simp
      _ = _ := by
        rw [advance G p,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold f
        split <;> ring
  simp_rw [part]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  apply congrArg (· + outflow G S w n)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold f
  rw [← Finset.sum_mul,← Finset.sum_div,eig]
  ring

/-- A local cap counts just the critical classes reachable from the start. -/
def Limit (a : V) (k : ℕ) : Prop :=
  ∀ cs, Chain G cs → (∀ S ∈ cs, ∃ b ∈ S, G.reach a b) → cs.length ≤ k

theorem local_bound (p : 0 < rho G) (a : V) (m : ℕ) (cap : Limit G a m) :
    Bound m (X G a) := by
  let bad := {x : V | ¬ ∀ k, Limit G x k → Bound k (X G x)}
  by_contra no
  have ha : a ∈ bad := fun h => no (h m cap)
  obtain ⟨x,hx,_,last⟩ := minimal_reachable G bad ha
  let S := G.component x
  have sc : G.isSCC S := ⟨x,rfl⟩
  have mem : x ∈ S := ⟨self_reach G x,self_reach G x⟩
  obtain ⟨w,hw,e⟩ := left G sc
  let y (n : ℕ) := ∑ i : S, w i * X G i.val n
  have term (i : S) (n : ℕ) := mul_nonneg (hw i).le (nonneg G p i.val n)
  have yn (n : ℕ) : 0 ≤ y n := Finset.sum_nonneg fun i _ => term i n
  have q : 0 ≤ inside G S / rho G := div_nonneg ENNReal.toReal_nonneg p.le
  apply hx
  intro k h
  have out (d : ℕ) (ok : ∀ j, G.reach x j → j ∉ S → Limit G j d) :
      Bound d (outflow G S w) := by
    apply sum_bound (fun i : S => fun n => ∑ j : V,
      if j ∈ S then 0 else (w i * (G.adj i.val j : ℝ) / rho G)*X G j n)
    intro i
    apply sum_bound (fun j : V => fun n =>
      if j ∈ S then 0 else (w i * (G.adj i.val j : ℝ) / rho G)*X G j n)
    intro j
    by_cases hj : j ∈ S
    · exact ⟨0,le_rfl,fun n => by simp [hj]⟩
    by_cases z : G.adj i.val j = 0
    · exact ⟨0,le_rfl,fun n => by simp [hj,z]⟩
    have ij : G.reach i.val j := ⟨1,(InternalWalks.pow_pos_iff G _ _ _).mp
      (by rw [pow_one]; exact Nat.pos_of_ne_zero z)⟩
    have path := reach_trans G (same_scc G sc mem i.property) ij
    have good : ∀ r, Limit G j r → Bound r (X G j) := by
      by_contra fail
      exact hj ⟨path,last j fail path⟩
    exact comparison (good d (ok j path hj)) (w i * (G.adj i.val j : ℝ) / rho G)
      (div_nonneg (mul_nonneg (hw i).le (Nat.cast_nonneg _)) p.le) (fun n => by simp [hj])
  have bounded : Bound k y := by
    rcases (inside_le sc).lt_or_eq with sub | eq
    · have b : Bound k (outflow G S w) := by
        apply out
        intro j xj _ cs ch fromj
        apply h cs ch
        intro T ht
        obtain ⟨z,hz,jz⟩ := fromj T ht
        exact ⟨z,hz,reach_trans G xj jz⟩
      exact (scalar yn q (weighted G p S w e) b).1 ((div_lt_one p).mpr sub)
    have crit : Critical G S := ⟨sc,p,eq⟩
    have kp : 1 ≤ k := by
      have c : Chain G [S] := chain_cons.mpr ⟨crit,by simp,by simp,nil_chain G⟩
      apply h [S] c
      intro T mT
      have ht : T = S := List.mem_singleton.mp mT
      rw [ht]
      exact ⟨x,mem,self_reach G x⟩
    have b : Bound (k-1) (outflow G S w) := by
      apply out
      intro j xj hj cs ch fromj
      have fromx (T) (ht : T ∈ cs) : ∃ z ∈ T, G.reach x z := by
        obtain ⟨z,hz,jz⟩ := fromj T ht
        exact ⟨z,hz,reach_trans G xj jz⟩
      have fresh : S ∉ cs := by
        intro mS
        obtain ⟨z,hz,jz⟩ := fromj S mS
        exact hj ⟨xj,reach_trans G jz (same_scc G sc hz mem)⟩
      have ext : Chain G (S::cs) :=
        chain_cons.mpr ⟨crit,fresh,fun T ht => ⟨x,mem,fromx T ht⟩,ch⟩
      have l := h _ ext (by
        intro T mt
        rcases List.mem_cons.mp mt with eqT | ht
        · rw [eqT]; exact ⟨x,mem,self_reach G x⟩
        exact fromx T ht)
      rw [List.length_cons] at l
      omega
    have z := (scalar yn q (weighted G p S w e) b).2 (by rw [eq,div_self p.ne'])
    rwa [Nat.sub_add_cancel kp] at z
  let i : S := ⟨x,mem⟩
  apply comparison bounded (w i)⁻¹ (inv_nonneg.mpr (hw i).le)
  intro n
  rw [← div_eq_inv_mul,le_div_iff₀ (hw i),mul_comm]
  exact Finset.single_le_sum (f := fun j : S => w j * X G j.val n)
    (fun j _ => term j n) (Finset.mem_univ i)

def total (n : ℕ) : ℝ := ∑ i, ∑ j, ((G.adj ^ n) i j : ℝ)

attribute [local instance] Walks.walkEnum

theorem named (n : ℕ) :
    total G n = ∑ i, ∑ j, (Fintype.card (G.Walk i j n) : ℝ) := by
  simp only [total,Walks.pow_apply]

theorem upper (p : 0 < rho G) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    total G n ≤ C * (n+1 : ℝ)^(maximum G - 1) * rho G ^ n := by
  obtain ⟨C,hc,bd⟩ := sum_bound (X G) (k := maximum G)
    (fun i => local_bound G p i _ (fun _ ch _ => le_maximum ch))
  refine ⟨C+1,by linarith,fun n => ?_⟩
  rw [← div_le_iff₀ (pow_pos p n),total,Finset.sum_div]
  exact (bd n).1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- A positive radius forces a nonempty critical chain. Otherwise even
the accumulated normalized rows would stay bounded. -/
theorem height_pos (p : 0 < rho G) : 0 < maximum G := by
  letI : Nonempty V := nonempty_of_pos p
  obtain ⟨v,hv,⟨a,ha⟩,e⟩ := Positive.modulus G.adj
  let M := ∑ j, v j
  have top (i : V) : v i ≤ M :=
    Finset.single_le_sum (f := v) (fun j _ => hv j) (Finset.mem_univ i)
  have mp := ha.trans_le (top a)
  have dom (n : ℕ) (i : V) : v i ≤ M * X G i n := by
    induction n generalizing i with
    | zero => simpa [initial] using top i
    | succ n ih =>
      apply le_of_mul_le_mul_left _ p
      rw [mul_left_comm (rho G) M,advance G p,Finset.mul_sum]
      apply (e i).trans
      change ∑ j, (G.adj i j : ℝ) * v j ≤ _
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm M]
      exact mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)
  by_contra fail
  have zero := Nat.eq_zero_of_not_pos fail
  obtain ⟨C,_,b⟩ := local_bound G p a (maximum G) (fun _ ch _ => le_maximum ch)
  obtain ⟨n,hn⟩ := exists_nat_gt (M*C/v a)
  apply (not_le_of_gt ((div_lt_iff₀ ha).mp hn))
  calc
    _ = ∑ _i ∈ Finset.range n, v a := by simp
    _ ≤ ∑ i ∈ Finset.range n, M * X G a i := Finset.sum_le_sum fun i _ => dom i a
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa [zero] using (b n).2) mp.le

/-- A fixed path costs only a constant even when both row counts have the
same length. The multiplicity of extending a free end by one step is bounded. -/
theorem path_bound (p : 0 < rho G) {a b : V} (path : G.reach a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, X G b n ≤ C * X G a n := by
  let d := 1 + ∑ i, ∑ j, (G.adj i j : ℝ)
  have dp : 0 < d := by unfold d; positivity
  have grow (n : ℕ) (i : V) : rho G * X G i (n+1) ≤ d * X G i n := by
    induction n generalizing i with
    | zero =>
      rw [advance G p,initial,mul_one]
      simp only [initial,mul_one]
      apply le_trans (Finset.single_le_sum (f := fun k => ∑ j, (G.adj k j : ℝ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
      exact le_add_of_nonneg_left zero_le_one
    | succ n ih =>
      apply le_of_mul_le_mul_left _ p
      rw [mul_left_comm (rho G) d,advance G p i n,advance G p i (n+1),
        Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm (rho G),mul_left_comm d]
      exact mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)
  have edge (e : E) (n : ℕ) : X G (G.dst e) n ≤ d * X G (G.src e) n := by
    apply le_trans _ (grow n (G.src e))
    rw [advance G p]
    have count : 0 < G.adj (G.src e) (G.dst e) := by
      change 0 < (Finset.univ.filter fun u => G.src u = G.src e ∧ G.dst u = G.dst e).card
      exact Finset.card_pos.mpr ⟨e,by simp⟩
    apply le_trans _ (Finset.single_le_sum (f := fun j => (G.adj (G.src e) j : ℝ)*X G j n)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (nonneg G p j n)) (Finset.mem_univ (G.dst e)))
    exact le_mul_of_one_le_left (nonneg G p _ _) (by exact_mod_cast
      (show 1 ≤ G.adj (G.src e) (G.dst e) from count))
  obtain ⟨n,⟨w⟩⟩ := path
  induction w with
  | nil _ => exact ⟨1,one_pos,fun n => by simp⟩
  | cons e tail ih =>
    obtain ⟨C,hC,est⟩ := ih
    refine ⟨C*d,mul_pos hC dp,fun n => ?_⟩
    rw [mul_assoc]
    exact (est n).trans (mul_le_mul_of_nonneg_left (edge e n) hC.le)

/-- A uniform lower bound for the forward difference raises the power by one. -/
theorem accumulate {k : ℕ} {a : ℕ → ℝ} (start : 0 < a 0)
    (c : ℝ) (hc : 0 < c)
    (gain : ∀ n : ℕ, (n+1 : ℝ)^k ≤ c * (a (n+1)-a n)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, (n+1 : ℝ)^(k+1) ≤ D*a n := by
  have diff (j : ℕ) (x : ℝ) (hx : 1 ≤ x) :
      (x+1)^(j+1) ≤ x^(j+1) + (3 : ℝ)^(j+1)*x^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have xp : 0 ≤ x := by linarith
      have l : x^(j+1) ≤ (3 : ℝ)^(j+1)*x^(j+1) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have m := mul_le_mul_of_nonneg_left hx
        (show 0 ≤ (3 : ℝ)^(j+1)*x^j by positivity)
      have u := mul_le_mul_of_nonneg_right ih (show 0 ≤ x+1 by linarith)
      simp only [pow_succ] at l m u ⊢
      linarith only [u,l,m]
  let D := (a 0)⁻¹ + 3^(k+1)*c
  have pos : 0 < D := add_pos (inv_pos.mpr start) (by positivity)
  refine ⟨D,pos,fun n => ?_⟩
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_pow]
    unfold D
    rw [add_mul,inv_mul_cancel₀ start.ne']
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) start.le)
  | succ n ih =>
    have inc : 0 ≤ a (n+1)-a n := nonneg_of_mul_nonneg_right
      (le_trans (by positivity) (gain n)) hc
    have h := mul_le_mul_of_nonneg_left (gain n) (show 0 ≤ (3 : ℝ)^(k+1) by positivity)
    have extra := mul_nonneg (inv_nonneg.mpr start.le) inc
    rw [Nat.cast_succ]
    unfold D at ih ⊢
    linarith only [ih,h,extra,diff k (n+1) (by simp)]

theorem first_exit {S : Set V} {x z : V} (hx : x ∈ S) (hz : z ∉ S) (path : G.reach x z) :
    ∃ i : S, ∃ j ∉ S, 0 < G.adj i.val j ∧ G.reach j z := by
  obtain ⟨n,⟨w⟩⟩ := path
  induction w with
  | nil _ => exact (hz hx).elim
  | cons e tail ih =>
    by_cases h : G.dst e ∈ S
    · apply ih <;> assumption
    refine ⟨⟨_,hx⟩,_,h,?_,_,⟨tail⟩⟩
    change 0 < (Finset.univ.filter fun a => G.src a = G.src e ∧ G.dst a = G.dst e).card
    exact Finset.card_pos.mpr ⟨e,by simp⟩

/-- Every start in the first critical class works, with unrestricted endpoint. -/
theorem chain_estimate (p : 0 < rho G) {S : Set V} {cs : List (Set V)}
    (ch : Chain G (S::cs)) {a : V} (ha : a ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (n+1 : ℝ)^cs.length ≤ c * X G a n := by
  obtain ⟨crit,fresh,links,tail⟩ := chain_cons.mp ch
  obtain ⟨w,hw,e⟩ := left G crit.1
  let y (n : ℕ) := ∑ i : S, w i * X G i.val n
  have y0 : 0 < y 0 := by
    haveI : Nonempty S := ⟨⟨a,ha⟩⟩
    unfold y
    simp only [initial,mul_one]
    exact Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have dy (n : ℕ) : y (n+1)-y n = outflow G S w n := by
    have b := weighted G p S w e n
    rw [crit.2.2,div_self p.ne',one_mul] at b
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm (outflow G S w n)]
    exact b
  have nn (i : S) (j : V) (n : ℕ) :
      0 ≤ if j ∈ S then 0 else (w i * (G.adj i.val j : ℝ) / rho G)*X G j n := by
    split
    · exact le_rfl
    exact mul_nonneg (div_nonneg (mul_nonneg (hw i).le (Nat.cast_nonneg _)) p.le)
      (nonneg G p j n)
  have h (i : S) := path_bound G p (same_scc G crit.1 ha i.property)
  choose d hd ub using h
  let D := ∑ i : S, w i*d i
  have dp : 0 < D := Finset.sum_pos (fun i _ => mul_pos (hw i) (hd i))
    ⟨⟨a,ha⟩,Finset.mem_univ _⟩
  have cmp (n : ℕ) : y n ≤ D*X G a n := by
    unfold y D
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ub i n) (hw i).le
  suffices ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (n+1 : ℝ)^cs.length ≤ c * y n by
    obtain ⟨c,hc,b⟩ := this
    refine ⟨c*D,mul_pos hc dp,fun n => ?_⟩
    rw [mul_assoc]
    exact (b n).trans (mul_le_mul_of_nonneg_left (cmp n) hc.le)
  cases cs with
  | nil =>
    refine ⟨(y 0)⁻¹,inv_pos.mpr y0,fun n => ?_⟩
    have low : y 0 ≤ y n := by
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        apply ih.trans
        rw [← sub_nonneg,dy]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nn i j n
    simpa [inv_mul_cancel₀ y0.ne'] using mul_le_mul_of_nonneg_left low (inv_nonneg.mpr y0.le)
  | cons T ts =>
    obtain ⟨x,hx,z,hz,path⟩ := links T (by simp)
    have outside : z ∉ S := by
      intro hz'
      have eq : T = S := (scc_eq_component (tail.1 T (by simp)).1 hz).trans
        (scc_eq_component crit.1 hz').symm
      exact fresh (by simp [eq])
    obtain ⟨i,j,hj,edge,next⟩ := first_exit G hx outside path
    obtain ⟨c,hc,b⟩ := chain_estimate p tail hz
    obtain ⟨k,hk,up⟩ := path_bound G p next
    let r := w i * (G.adj i.val j : ℝ) / rho G
    have hr : 0 < r := div_pos (mul_pos (hw i) (Nat.cast_pos.mpr edge)) p
    rw [List.length_cons]
    apply accumulate y0 (c*k/r) (div_pos (mul_pos hc hk) hr)
    intro n
    have take : r*X G j n ≤ outflow G S w n := by
      have l := Finset.single_le_sum
        (fun v (_ : v ∈ (Finset.univ : Finset V)) => nn i v n) (Finset.mem_univ j)
      rw [if_neg hj] at l
      exact l.trans (Finset.single_le_sum
        (fun u (_ : u ∈ (Finset.univ : Finset S)) =>
          Finset.sum_nonneg fun v _ => nn u v n) (Finset.mem_univ i))
    rw [dy]
    calc
      _ ≤ c * X G z n := b n
      _ ≤ c * (k * X G j n) := mul_le_mul_of_nonneg_left (up n) hc.le
      _ = c*k/r * (r*X G j n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left take (div_pos (mul_pos hc hk) hr).le
termination_by cs.length

theorem lower (p : 0 < rho G) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    c * (n+1 : ℝ)^(maximum G - 1) * rho G ^ n ≤ total G n := by
  obtain ⟨cs,h,len⟩ := maximum_attained G
  cases cs with
  | nil =>
    have pos := height_pos G p
    rw [List.length_nil] at len
    omega
  | cons S cs =>
    obtain ⟨a,ha⟩ := scc_nonempty (chain_cons.mp h).1.1
    obtain ⟨c,hc,b⟩ := chain_estimate G p h ha
    refine ⟨c⁻¹,inv_pos.mpr hc,fun n => ?_⟩
    rw [← len,List.length_cons,Nat.add_sub_cancel,← le_div_iff₀ (pow_pos p n),
      total,Finset.sum_div]
    apply le_trans _ (Finset.single_le_sum (f := fun j => X G j n)
      (fun j _ => nonneg G p j n) (Finset.mem_univ a))
    rw [inv_mul_le_iff₀ hc]
    exact b n

end P2A.WalkGrowth
