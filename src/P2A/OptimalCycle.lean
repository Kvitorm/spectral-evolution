import P2A.CycleRemoval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A simple cycle attaining minimum cost per edge and the induced visit rate.
The rank is used only on edges of cost zero. Budgets are nonnegative. -/
namespace P2A.OptimalCycle

open P2A.BudgetWalk P2A.CycleRemoval Filter Topology

universe u
variable {V : Type u} [Fintype V] (cost : V → V → Option ℕ)
  (rank : V → Fin (Fintype.card V))

/-- Choose a least cost separately for each realizable length, then minimize
over the finite set of such lengths. A return after r edges scores r+1. -/
theorem select_cycle (up : Ranked cost rank) (has : ∃ z d r, Simple cost z d r) :
    ∃ z d r, Simple cost z d r ∧ 0 < r ∧ 0 < d ∧
      ∀ a w k, Simple cost a w k → d*k ≤ r*w := by
  classical
  let P := fun k w => ∃ a, Simple cost a w k
  let D := fun k => if h : ∃ w, P k w then Nat.find h else 0
  let S := (Finset.range (Fintype.card V + 1)).filter fun k => ∃ w, P k w
  have mem : ∀ a w k, Simple cost a w k → k ∈ S := by
    intro a w k h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (simple_bound cost h)), w, a, h⟩
  have ne : S.Nonempty := by
    obtain ⟨a,w,k,h⟩ := has
    exact ⟨k, mem a w k h⟩
  obtain ⟨r,hr,minimal⟩ := S.exists_min_image (fun k => (D k : ℝ) / k) ne
  have ex : ∃ w, P r w := (Finset.mem_filter.mp hr).2
  have picked : P r (D r) := by
    dsimp only [D]
    rw [dif_pos ex]
    exact Nat.find_spec ex
  obtain ⟨z,cz⟩ := picked
  refine ⟨z,D r,r,cz,?_⟩
  obtain ⟨xs,tr,_,pos,eq⟩ := cz
  have pr : 0 < r := eq.symm ▸ pos
  have walk : Walk cost z z (D r) (r+1) := (walk_iff cost).mpr ⟨xs,tr,by rw [eq]⟩
  refine ⟨pr, closed_positive cost rank up walk (by omega), ?_⟩
  intro a w k h
  have pk : 0 < k := by
    obtain ⟨ys,_,_,p,e⟩ := h
    omega
  have cmp := (div_le_div_iff₀ (by exact_mod_cast pr : (0:ℝ) < r)
    (by exact_mod_cast pk : (0:ℝ) < k)).mp (minimal k (mem a w k h))
  have best : D k ≤ w := by
    have feasible : ∃ v, P k v := ⟨w,a,h⟩
    dsimp only [D]
    rw [dif_pos feasible]
    exact Nat.find_min' feasible (show P k w from ⟨a,h⟩)
  have natCmp : D r * k ≤ D k * r := by exact_mod_cast cmp
  rw [Nat.mul_comm r w]
  exact natCmp.trans (Nat.mul_le_mul_right r best)

/-- The reduced reciprocal mean satisfies the same comparison. -/
theorem reduce_rate {z : V} {d r : ℕ} (cyc : Simple cost z d r)
    (pr : 0 < r) (pd : 0 < d)
    (best : ∀ a w k, Simple cost a w k → d*k ≤ r*w) :
    ∃ p q : ℕ, 0 < p ∧ p ≤ Fintype.card V ∧ 0 < q ∧ Nat.Coprime p q ∧
      q*r = p*d ∧ ∀ a w k, Simple cost a w k → q*k ≤ p*w := by
  let g := Nat.gcd r d
  let p := r / g
  let q := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d pr
  have rp : p*g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r d)
  have dq : q*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right r d)
  have pp : 0 < p := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at rp; omega
  have pq : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at dq; omega
  refine ⟨p,q,pp,(Nat.div_le_self r g).trans (simple_bound cost cyc),pq,
    Nat.coprime_div_gcd_div_gcd hg,?_,?_⟩
  · calc
      q*r = q*(p*g) := by rw [rp]
      _ = p*(q*g) := by ring
      _ = p*d := by rw [dq]
  · intro a w k h
    apply Nat.le_of_mul_le_mul_right _ hg
    calc
      q*k*g = q*g*k := Nat.mul_right_comm _ _ _
      _ = d*k := by rw [dq]
      _ ≤ r*w := best a w k h
      _ = p*g*w := by rw [rp]
      _ = p*w*g := Nat.mul_right_comm _ _ _

omit [Fintype V] in
/-- Exact additive decomposition, including a terminal singleton. -/
theorem closed_rate {p q : ℕ}
    (best : ∀ a w k, Simple cost a w k → q*k ≤ p*w)
    (a : V) (w k : ℕ) (walk : Walk cost a a w (k+1)) : q*k ≤ p*w := by
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    by_cases zero : k = 0
    · simp [zero]
    obtain ⟨xs,tr,len⟩ := (walk_iff cost).mp walk
    have dup : ¬ (xs ++ [a]).Nodup := by
      cases xs with
      | nil => simp at len; contradiction
      | cons x xs =>
        have hx : x = a := (show x = a ∧ _ from tr).1
        simp [hx]
    obtain ⟨b,d,r,v,m,cyc,_,rest,total,split,pos⟩ :=
      P2A.CycleRemoval.remove cost tr dup
    have small := ih m (by omega) v rest
    rw [show k = m+r by omega, total, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add small (best b d r cyc)

variable [Nonempty V]

/-- The lower estimate retains the initial visit and loses only a remainder
strictly smaller than d. The upper estimate retains the residual path. -/
theorem budget_bounds (up : Ranked cost rank) {z : V} {d r p q : ℕ}
    (cyc : Simple cost z d r) (pd : 0 < d) (rel : q*r = p*d)
    (best : ∀ a w k, Simple cost a w k → q*k ≤ p*w) (T : ℕ) :
    (q : ℝ) - p*((d:ℝ)-1) ≤ (q:ℝ)*B cost T - (p:ℝ)*T ∧
      (q:ℝ)*B cost T - (p:ℝ)*T ≤ (q:ℝ)*Fintype.card V := by
  obtain ⟨xs,tr,_,_,eq⟩ := cyc
  have walk : Walk cost z z d (r+1) := (walk_iff cost).mpr ⟨xs,tr,by rw [eq]⟩
  have lo := Nat.mul_le_mul_left q (lower cost rank up walk T)
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, rel, Nat.mul_assoc] at lo
  have rem := Nat.mod_lt T pd
  have le : T + 1 ≤ d*(T/d) + d := by have := Nat.mod_add_div T d; omega
  have bot := Nat.mul_le_mul_left p le
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at bot
  have low : q + (p*T+p) ≤ q*B cost T + p*d := by omega
  have lowR : (q:ℝ) + ((p:ℝ)*T+p) ≤ (q:ℝ)*B cost T + (p:ℝ)*d := by exact_mod_cast low
  have highR : (q:ℝ)*B cost T ≤ (q:ℝ)*Fintype.card V + (p:ℝ)*T := by
    exact_mod_cast upper cost rank up p q best T
  constructor <;> linarith

omit [Nonempty V] in
/-- The same fixed constants work for every height in the shifted sandwich. -/
theorem shift_bound {p q d : ℕ}
    (bounds : ∀ T, (q : ℝ) - p*((d:ℝ)-1) ≤ (q:ℝ)*B cost T - (p:ℝ)*T ∧
      (q:ℝ)*B cost T - (p:ℝ)*T ≤ (q:ℝ)*Fintype.card V)
    (H : ℕ → ℕ) (L K : ℕ)
    (sand : ∀ t ≥ L, B cost (t-L) ≤ H t ∧ H t ≤ B cost (t-L) + K)
    (t : ℕ) (ht : L ≤ t) :
    |(q:ℝ)*H t - (p:ℝ)*t| ≤
      max ((p:ℝ)*(L+(d:ℝ))) ((q:ℝ)*(Fintype.card V+(K:ℝ))) := by
  obtain ⟨lo,hi⟩ := bounds (t-L)
  have low : (B cost (t-L):ℝ) ≤ H t := by exact_mod_cast (sand t ht).1
  have high : (H t:ℝ) ≤ B cost (t-L) + (K:ℝ) := by exact_mod_cast (sand t ht).2
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [Nat.cast_sub ht] at lo hi
  apply abs_le.mpr
  constructor
  · refine (neg_le_neg (le_max_left _ _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left low hq, Nat.cast_nonneg (α := ℝ) p]
  · refine le_trans ?_ (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left high hq,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) L)]

/-- Bounded error implies a genuine limit along natural times. -/
theorem slope {p q L : ℕ} {C : ℝ} (hq : 0 < q) (H : ℕ → ℕ)
    (bound : ∀ t ≥ L, |(q:ℝ)*H t - (p:ℝ)*t| ≤ C) :
    Tendsto (fun t : ℕ => (H t:ℝ)/t) atTop (𝓝 ((p:ℝ)/q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pq : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (ε*q))
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop (n+1)] with t ht tn
  have pt : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have big := (div_lt_iff₀ (mul_pos he pq)).mp
    (hn.trans (show (n:ℝ) < t by exact_mod_cast (show n < t by omega)))
  rw [Real.dist_eq, show (H t:ℝ)/t - (p:ℝ)/q =
    ((q:ℝ)*H t - (p:ℝ)*t) / (t*(q:ℝ)) by field_simp,
    abs_div, abs_of_pos (mul_pos pt pq), div_lt_iff₀ (mul_pos pt pq)]
  exact (bound t ht).trans_lt (by linarith)

/-- Joint witness. No condition on endpoint recurrences or on early heights. -/
theorem cyclic (up : Ranked cost rank) (has : ∃ z d r, Simple cost z d r) :
    ∃ (z : V) (d r p q : ℕ), Simple cost z d r ∧ 0 < r ∧ 0 < d ∧
      (∀ a w k, Simple cost a w k → d*k ≤ r*w) ∧
      0 < p ∧ p ≤ Fintype.card V ∧ 0 < q ∧ Nat.Coprime p q ∧ q*r = p*d ∧
      (∀ a w k, Walk cost a a w (k+1) → q*k ≤ p*w) ∧
      (∀ T, (q:ℝ) - p*((d:ℝ)-1) ≤ (q:ℝ)*B cost T - (p:ℝ)*T ∧
        (q:ℝ)*B cost T - (p:ℝ)*T ≤ (q:ℝ)*Fintype.card V) ∧
      ∀ (H : ℕ → ℕ) (L K : ℕ),
        (∀ t ≥ L, B cost (t-L) ≤ H t ∧ H t ≤ B cost (t-L) + K) →
        (∀ t ≥ L, |(q:ℝ)*H t - (p:ℝ)*t| ≤
          max ((p:ℝ)*(L+(d:ℝ))) ((q:ℝ)*(Fintype.card V+(K:ℝ)))) ∧
        Tendsto (fun t : ℕ => (H t:ℝ)/t) atTop (𝓝 ((p:ℝ)/q)) := by
  obtain ⟨z,d,r,cyc,pr,pd,best⟩ := select_cycle cost rank up has
  obtain ⟨p,q,pp,le,pq,cp,rel,rate⟩ := reduce_rate cost cyc pr pd best
  have b := budget_bounds cost rank up cyc pd rel rate
  refine ⟨z,d,r,p,q,cyc,pr,pd,best,pp,le,pq,cp,rel,closed_rate cost rate,b,?_⟩
  intro H L K sand
  have e := shift_bound cost b H L K sand
  exact ⟨e, slope pq H e⟩

end P2A.OptimalCycle
