import P2A.FastRecurrence
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod

/-! Transfer a common endpoint translation through the finite tail formula.
An absent delay contributes no candidate, even at arbitrarily large times. -/
namespace P2A.TailTranslation

open P2A.BudgetWalk P2A.FastRecurrence

universe u
variable {V : Type u} {K L C p q N R : ℕ}
  {m : V → Fin (K+1) → Option ℕ} {F : V → ℕ → ℕ} {H : ℕ → ℕ}
  {fast : Set V}

/-- The maximum is specified by upper bounds and attainment. The fixed term
C may be instantiated with H (L-1). Only fitting delays are evaluated. -/
def Tail (F : V → ℕ → ℕ) (m : V → Fin (K+1) → Option ℕ)
    (L C : ℕ) (H : ℕ → ℕ) : Prop :=
  (∀ a, m a 0 = some L) ∧
  ∀ t ≥ L, C ≤ H t ∧
    (∀ a k d, m a k = some d → d ≤ t → F a (t-d) + k.val ≤ H t) ∧
    (H t = C ∨ ∃ a k d, m a k = some d ∧ d ≤ t ∧ H t = F a (t-d) + k.val)

variable [Fintype V]

/-- Eventually precisely the finite delays fit. In fact all their remaining
budgets can be required to exceed any fixed threshold simultaneously. -/
theorem stable (m : V → Fin (K+1) → Option ℕ) (B : ℕ) :
    ∃ T, ∀ t ≥ T, ∀ a k d, m a k = some d → d ≤ t ∧ B ≤ t-d := by
  let P := fun i : V × Fin (K+1) => fun t : ℕ =>
    ∀ d, m i.1 i.2 = some d → d ≤ t ∧ B ≤ t-d
  have each : ∀ i, ∃ T, ∀ t ≥ T, P i t := by
    intro i
    cases h : m i.1 i.2 with
    | none =>
      refine ⟨0,?_⟩
      intro t _ d hd
      rw [h] at hd
      contradiction
    | some n =>
      refine ⟨n+B,?_⟩
      intro t ht d hd
      rw [h] at hd
      have := Option.some.inj hd
      omega
  obtain ⟨T,all⟩ := uniform each
  exact ⟨T,fun t ht a k => all t ht (a,k)⟩

/-- One fixed fast zero-index term eventually beats both the constant
and every delayed term from outside the fast set. -/
theorem dominates (tail : Tail F m L C H) (ne : fast.Nonempty) (hp : 0 < p)
    (bd : Bounded fast (residual p q F) N R) (slow : Slow fast p q F) :
    ∃ a ∈ fast, ∃ T ≥ L, ∀ t ≥ T,
      m a 0 = some L ∧ C < F a (t-L) ∧
      ∀ b ∉ fast, ∀ k d, m b k = some d → d ≤ t →
        F b (t-d) + k.val < F a (t-L) := by
  obtain ⟨a,ha⟩ := ne
  let A := R + p*L
  have low : ∀ t ≥ N+L, p*t ≤ q*F a (t-L) + A := by
    intro t ht
    have lo := lower_nat (bd (t-L) (by omega) a ha).1
    calc
      p*t = p*((t-L)+L) := by rw [Nat.sub_add_cancel (by omega : L ≤ t)]
      _ ≤ q*F a (t-L) + A := by rw [Nat.mul_add]; unfold A; omega
  let loses := fun i : V × Fin (K+1) => fun t : ℕ =>
    i.1 ∉ fast → ∀ d, m i.1 i.2 = some d → d ≤ t →
      F i.1 (t-d) + i.2.val < F a (t-L)
  have each : ∀ i, ∃ U, ∀ t ≥ U, loses i t := by
    intro i
    by_cases hf : i.1 ∈ fast
    · exact ⟨0, fun _ _ h => (h hf).elim⟩
    obtain ⟨r,s,D,M,_,gap,bound⟩ := slow i.1 hf
    obtain ⟨B,fit⟩ := stable m M
    let E := D + s*i.2.val
    refine ⟨N+L+B+q*(s+E)+s*A+1,?_⟩
    intro t ht _ d hd _
    have hi : s*(F i.1 (t-d) + i.2.val) ≤ r*t + E := by
      have le := (bound (t-d) (fit t (by omega) i.1 i.2 d hd).2).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.sub_le t d)) D)
      rw [Nat.mul_add]
      unfold E
      omega
    have win := slow_loses gap (low t (by omega)) hi (by omega)
    omega
  obtain ⟨U,all⟩ := uniform each
  refine ⟨a,ha,N+L+U+q*C+A+1,by omega,?_⟩
  intro t ht
  refine ⟨tail.1 a,?_,fun b hb k => all t (by omega) (b,k) hb⟩
  by_contra! h
  have h1 : 1*t ≤ p*t := Nat.mul_le_mul_right t hp
  have h2 := Nat.mul_le_mul_left q h
  have h3 := low t (by omega)
  omega

/-- Every late maximum has a fast witness, even when a tie is possible. -/
theorem fast_max (tail : Tail F m L C H) (ne : fast.Nonempty) (hp : 0 < p)
    (bd : Bounded fast (residual p q F) N R) (slow : Slow fast p q F) :
    ∃ T ≥ L, ∀ t ≥ T, ∃ a ∈ fast, ∃ k d,
      m a k = some d ∧ d ≤ t ∧ H t = F a (t-d) + k.val := by
  obtain ⟨a,_,T,late,win⟩ := dominates tail ne hp bd slow
  refine ⟨T,late,?_⟩
  intro t ht
  obtain ⟨zero,large,beats⟩ := win t ht
  obtain ⟨_,upper,att⟩ := tail.2 t (late.trans ht)
  have le : F a (t-L) ≤ H t := by
    simpa using upper a 0 L zero (late.trans ht)
  rcases att with eq | ⟨b,k,d,hd,fit,eq⟩
  · omega
  have hb : b ∈ fast := by
    by_contra h
    have := beats b h k d hd fit
    omega
  exact ⟨b,hb,k,d,hd,fit,eq⟩

/-- Transfer a common translation. The maximizing pair is allowed to change.
Coprimality is only needed upstream when constructing Translation. -/
theorem period (tail : Tail F m L C H) (ne : fast.Nonempty)
    (hp : 0 < p) (hq : 0 < q)
    (bd : Bounded fast (residual p q F) N R) (slow : Slow fast p q F)
    (tr : Translation fast p q F) :
    ∃ U P J : ℕ, 0 < U ∧ 0 < P ∧ q ∣ P ∧ J = p*P/q ∧ q*J = p*P ∧
      (J:ℝ)/P = (p:ℝ)/q ∧ ∀ t ≥ U, H (t+P) = H t + J := by
  obtain ⟨A,late,witness⟩ := fast_max tail ne hp bd slow
  obtain ⟨T,P,pos,dvd,step⟩ := tr
  obtain ⟨B,fit⟩ := stable m T
  let J := p*P/q
  have exactJ : q*J = p*P := Nat.mul_div_cancel' (dvd_mul_of_dvd_right dvd p)
  refine ⟨A+B+1,P,J,by omega,pos,dvd,rfl,exactJ,?_,?_⟩
  · apply (div_eq_div_iff (by exact_mod_cast pos.ne' : (P:ℝ) ≠ 0)
      (by exact_mod_cast hq.ne' : (q:ℝ) ≠ 0)).mpr
    rw [mul_comm (J:ℝ)]
    exact_mod_cast exactJ
  intro t ht
  have shift : ∀ a ∈ fast, ∀ k d, m a k = some d →
      F a (t+P-d) = F a (t-d) + J := by
    intro a ha k d hd
    obtain ⟨le,big⟩ := fit t (by omega) a k d hd
    rw [show t+P-d = t-d+P by omega]
    exact step (t-d) big a ha
  apply le_antisymm
  · obtain ⟨a,ha,k,d,hd,_,eq⟩ := witness (t+P) (by omega)
    have le := (tail.2 t (by omega)).2.1 a k d hd (fit t (by omega) a k d hd).1
    rw [shift a ha k d hd] at eq
    omega
  · obtain ⟨a,ha,k,d,hd,le,eq⟩ := witness t (by omega)
    have upper := (tail.2 (t+P) (by omega)).2.1 a k d hd (by omega)
    rw [shift a ha k d hd] at upper
    omega

/-- Acyclic alternative under eventual endpoint constancy. No nonempty fast
set is required, and the constant term may win forever. -/
theorem stabilizes (tail : Tail F m L C H)
    (ends : ∀ a, ∃ T x, ∀ n ≥ T, F a n = x) :
    ∃ U x, 0 < U ∧ (∀ t ≥ U, H t = x) ∧ ∀ t ≥ U, H (t+1) = H t + 0 := by
  choose start value h using ends
  have each : ∀ a, ∃ T, ∀ n ≥ T, F a n = value a :=
    fun a => ⟨start a,h a⟩
  obtain ⟨T,all⟩ := uniform each
  obtain ⟨B,fit⟩ := stable m T
  let U := L+B+1
  have cmp : ∀ t ≥ U, ∀ u ≥ U, H t ≤ H u := by
    intro t ht u hu
    unfold U at ht hu
    obtain ⟨hc,upper,_⟩ := tail.2 u (by omega)
    rcases (tail.2 t (by omega)).2.2 with eq | ⟨a,k,d,hd,_,eq⟩
    · exact eq.le.trans hc
    obtain ⟨le,bu⟩ := fit u (by omega) a k d hd
    have bt := (fit t (by omega) a k d hd).2
    have bound := upper a k d hd le
    rw [all (t-d) bt a] at eq
    rw [all (u-d) bu a] at bound
    exact eq.le.trans bound
  exact ⟨U,H U,by unfold U; omega,
    fun t ht => le_antisymm (cmp t ht U le_rfl) (cmp U le_rfl t ht),
    fun t ht => le_antisymm (cmp (t+1) (by omega) t ht) (cmp t ht (t+1) (by omega))⟩

/-- Cyclic specialization for the actual budget maxima. The fast estimates
and slow upper lines, as well as the suffix formula, are explicit premises. -/
theorem budget_period {w : V → V → Option ℕ} {rank : V → Fin (Fintype.card V)}
    {d : ℕ} (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (ne : fast.Nonempty) (hp : 0 < p) (hq : 0 < q) (cop : Nat.Coprime p q)
    (bd : Bounded fast (residual p q (Ba w)) N R) (slow : Slow fast p q (Ba w))
    (tail : Tail (Ba w) m L C H) :
    ∃ U P J : ℕ, 0 < U ∧ 0 < P ∧ q ∣ P ∧ J = p*P/q ∧ q*J = p*P ∧
      (J:ℝ)/P = (p:ℝ)/q ∧ ∀ t ≥ U, H (t+P) = H t + J :=
  period tail ne hp hq bd slow
    (P2A.FastRecurrence.actual up width pos ne hp hq cop bd slow)

end P2A.TailTranslation
