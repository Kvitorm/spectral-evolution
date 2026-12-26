import P2A.BudgetWalk
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eventual translation for fast endpoints

Natural budgets count visits. Residuals and edge increments are signed.
No bound or equality of residuals at the other endpoints is required.
-/

namespace P2A.FastRecurrence
open P2A.BudgetWalk
open scoped Classical

universe u
variable {V : Type u} {w : V → V → Option ℕ} {fast : Set V}
  {p q d N K : ℕ} {D E : V → ℕ → ℤ} {F : V → ℕ → ℕ}

def residual (p q : ℕ) (F : V → ℕ → ℕ) (a : V) (n : ℕ) : ℤ :=
  (q : ℤ) * F a n - (p : ℤ) * n

def Width (w : V → V → Option ℕ) (d : ℕ) : Prop :=
  ∀ b a c, w b a = some c → c ≤ d

/-- Maximality is expressed as domination together with a witness. -/
def Reduced (w : V → V → Option ℕ) (fast : Set V) (p q : ℕ)
    (D : V → ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ a ∈ fast,
    (∀ b ∈ fast, ∀ c, w b a = some c →
      D b (n-c) + q - (p : ℤ)*c ≤ D a n) ∧
    ∃ b ∈ fast, ∃ c, w b a = some c ∧ D a n = D b (n-c) + q - (p : ℤ)*c

def Bounded (fast : Set V) (D : V → ℕ → ℤ) (N K : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ a ∈ fast, -(K : ℤ) ≤ D a n ∧ D a n ≤ K

/-- Compare d vectors beginning at i and j. -/
def Window (fast : Set V) (d : ℕ) (D E : V → ℕ → ℤ) (i j : ℕ) : Prop :=
  ∀ k, k < d → ∀ a ∈ fast, D a (i+k) = E a (j+k)

def Period (fast : Set V) (D : V → ℕ → ℤ) (T P : ℕ) : Prop :=
  ∀ n, T ≤ n → ∀ a ∈ fast, D a (n+P) = D a n

theorem compare_at (r : Reduced w fast p q D N) (s : Reduced w fast p q E N)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) {a : V} (ha : a ∈ fast)
    (agree : ∀ b ∈ fast, ∀ c, w b a = some c → D b (i-c) = E b (j-c)) :
    D a i = E a j := by
  obtain ⟨left,b,hb,c,e,eq⟩ := r i hi a ha
  obtain ⟨right,y,hy,k,f,ey⟩ := s j hj a ha
  apply le_antisymm
  · rw [eq,agree b hb c e]
    exact right b hb c e
  · rw [ey,← agree y hy k f]
    exact left y hy k f

variable [Fintype V] {rank : V → Fin (Fintype.card V)}

/-- The next vector is determined in topological order on zero edges. -/
theorem update (up : Ranked w rank) (width : Width w d)
    (r : Reduced w fast p q D N) (s : Reduced w fast p q E N)
    {i j : ℕ} (hi : N ≤ i+d) (hj : N ≤ j+d) (same : Window fast d D E i j) :
    ∀ a ∈ fast, D a (i+d) = E a (j+d) := by
  suffices h : ∀ m : ℕ, ∀ a ∈ fast, (rank a).val < m → D a (i+d) = E a (j+d) from
    fun a ha => h _ a ha (rank a).isLt
  intro m
  induction m with
  | zero => intro a ha lt; omega
  | succ m ih =>
    intro a ha lt
    apply compare_at r s hi hj ha
    intro b hb c edge
    by_cases z : c = 0
    · subst c
      have lower := up b a edge
      exact ih b hb (by omega)
    · have bound := width b a c edge
      rw [show i+d-c = i+(d-c) by omega,show j+d-c = j+(d-c) by omega]
      exact same (d-c) (by omega) b hb

theorem slide (up : Ranked w rank) (width : Width w d)
    (r : Reduced w fast p q D N) (s : Reduced w fast p q E N)
    {i j : ℕ} (hi : N ≤ i+d) (hj : N ≤ j+d) (same : Window fast d D E i j) :
    ∀ m, Window fast d D E (i+m) (j+m) := by
  intro m
  induction m with
  | zero => exact same
  | succ m ih =>
    intro k hk a ha
    rw [show i+m.succ+k = i+m+(k+1) by omega,show j+m.succ+k = j+m+(k+1) by omega]
    by_cases small : k+1 < d
    · exact ih (k+1) small a ha
    · rw [show k+1 = d by omega]
      exact update up width r s (by omega) (by omega) ih a ha

/-- Compare finitely many starts. Entries outside fast are padded by zero. -/
theorem collision (bd : Bounded fast D N K) (d : ℕ) :
    ∃ i j : ℕ, N ≤ i ∧ i < j ∧ j ≤ N + Fintype.card (Fin d → V → Fin (2*K+1)) ∧
      Window fast d D D i j := by
  classical
  let H := Fin d → V → Fin (2*K+1)
  let M := Fintype.card H
  let enc : Fin (M+1) → H := fun i k a =>
    if ha : a ∈ fast then
      ⟨(D a (N+i.val+k.val) + K).toNat,by
        obtain ⟨lo,hi⟩ := bd (N+i.val+k.val) (by omega) a ha
        omega⟩
    else ⟨0,by omega⟩
  have dup : ∃ i j, i < j ∧ enc i = enc j := by
    by_contra no
    have inj : Function.Injective enc := by
      intro i j eq
      rcases lt_trichotomy i j with lt | same | gt
      · exact (no ⟨i,j,lt,eq⟩).elim
      · exact same
      · exact (no ⟨j,i,gt,eq.symm⟩).elim
    have small := Fintype.card_le_of_injective enc inj
    rw [Fintype.card_fin] at small
    exact Nat.not_succ_le_self M small
  obtain ⟨i,j,lt,eq⟩ := dup
  have ij : i.val < j.val := lt
  have last : j.val < M+1 := j.isLt
  refine ⟨N+i.val,N+j.val,by omega,by omega,?_,?_⟩
  · change N+j.val ≤ N+M
    omega
  · intro k hk a ha
    have val := congrArg Fin.val (congrFun (congrFun eq ⟨k,hk⟩) a)
    simp only [enc,dif_pos ha] at val
    have lo := (bd (N+i.val+k) (by omega) a ha).1
    have lo' := (bd (N+j.val+k) (by omega) a ha).1
    omega

/-- One period and one onset suffice for all fast coordinates. -/
theorem periodic (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (r : Reduced w fast p q D N) (bd : Bounded fast D N K) :
    ∃ T P, N ≤ T ∧ 0 < P ∧ Period fast D T P := by
  obtain ⟨i,j,hi,ij,_,same⟩ := collision bd d
  refine ⟨i,j-i,hi,by omega,?_⟩
  intro n hn a ha
  have eq := slide up width r r (by omega) (by omega) same (n-i) 0 pos a ha
  rw [show i+(n-i)+0 = n by omega,show j+(n-i)+0 = n+(j-i) by omega] at eq
  exact eq.symm

/-! ## Agreement on the previous d budgets -/

theorem next_vector (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (r : Reduced w fast p q D N) (s : Reduced w fast p q E N)
    {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (di : d ≤ i) (dj : d ≤ j)
    (prev : ∀ c, 1 ≤ c → c ≤ d → ∀ a ∈ fast, D a (i-c) = E a (j-c)) :
    ∀ a ∈ fast, D a i = E a j := by
  have same : Window fast d D E (i-d) (j-d) := by
    intro k hk a ha
    rw [show i-d+k = i-(d-k) by omega,show j-d+k = j-(d-k) by omega]
    exact prev (d-k) (by omega) (Nat.sub_le _ _) a ha
  have eq := update up width r s (by omega) (by omega) same
  rw [Nat.sub_add_cancel di,Nat.sub_add_cancel dj] at eq
  exact eq

theorem future (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (r : Reduced w fast p q D N) (s : Reduced w fast p q E N)
    {i j : ℕ} (hi : N ≤ i+d) (hj : N ≤ j+d) (same : Window fast d D E i j)
    (m : ℕ) : ∀ a ∈ fast, D a (i+m) = E a (j+m) :=
  slide up width r s hi hj same m 0 pos

/-! ## A repeated state and every later translate -/

theorem repeated (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (r : Reduced w fast p q D N) (bd : Bounded fast D N K) :
    ∃ T P, N ≤ T ∧ 0 < P ∧ T+P ≤ N + Fintype.card (Fin d → V → Fin (2*K+1)) ∧
      (∀ m, Window fast d D D (T+m) (T+P+m)) ∧ Period fast D T P := by
  obtain ⟨i,j,hi,ij,size,same⟩ := collision bd d
  obtain ⟨P,rfl⟩ := Nat.exists_eq_add_of_le ij.le
  have all := slide up width r r (by omega) (by omega) same
  refine ⟨i,P,hi,by omega,size,all,?_⟩
  intro n hn a ha
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  have eq := all m 0 pos a ha
  rw [show i+P+m+0 = i+m+P by omega] at eq
  exact eq.symm

omit [Fintype V] in
theorem multiples {T P : ℕ} (h : Period fast D T P) (k : ℕ) :
    Period fast D T (P*k) := by
  intro n hn a ha
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,h _ (by omega) a ha,ih]

/-! ## Integer residuals and the exact natural shift -/

omit [Fintype V] in
theorem scaled {T P : ℕ} (h : Period fast (residual p q F) T P)
    {n : ℕ} (hn : T ≤ n) {a : V} (ha : a ∈ fast) :
    q * F a (n+P) = q * F a n + p*P := by
  have eq := h n hn a ha
  unfold residual at eq
  rw [Nat.cast_add,mul_add] at eq
  have key : (q : ℤ) * F a (n+P) = (q : ℤ) * F a n + (p : ℤ)*P := by omega
  exact_mod_cast key

omit [Fintype V] in
theorem divides (nonempty : fast.Nonempty) (cop : Nat.Coprime p q)
    {T P : ℕ} (h : Period fast (residual p q F) T P) : q ∣ P := by
  obtain ⟨a,ha⟩ := nonempty
  have eq := scaled h (le_refl T) ha
  have dvd : q ∣ q * F a T + p*P := eq ▸ (dvd_mul_right q (F a (T+P)))
  have sub := Nat.dvd_sub dvd (dvd_mul_right q (F a T))
  rw [Nat.add_sub_cancel_left] at sub
  exact cop.symm.dvd_of_dvd_mul_left sub

omit [Fintype V] in
theorem shift (hq : 0 < q) {T P : ℕ} (h : Period fast (residual p q F) T P)
    (dvd : q ∣ P) {n : ℕ} (hn : T ≤ n) {a : V} (ha : a ∈ fast) :
    F a (n+P) = F a n + p*P/q := by
  apply Nat.eq_of_mul_eq_mul_left hq
  rw [scaled h hn ha,Nat.mul_add,Nat.mul_div_cancel' (dvd_mul_of_dvd_right dvd p)]

def Translation (fast : Set V) (p q : ℕ) (F : V → ℕ → ℕ) : Prop :=
  ∃ T P : ℕ, 0 < P ∧ q ∣ P ∧
    ∀ n, T ≤ n → ∀ a ∈ fast, F a (n+P) = F a n + p*P/q

theorem translate (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (ne : fast.Nonempty) (hq : 0 < q) (cop : Nat.Coprime p q)
    (r : Reduced w fast p q (residual p q F) N)
    (bd : Bounded fast (residual p q F) N K) : Translation fast p q F := by
  obtain ⟨T,P,_,positive,period⟩ := periodic up width pos r bd
  have dvd := divides ne cop period
  exact ⟨T,P,positive,dvd,fun _ hn _ ha => shift hq period dvd hn ha⟩

/-! ## Eliminate the singleton and slow predecessors -/

def Dominates (w : V → V → Option ℕ) (fast : Set V) (F : V → ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ a ∈ fast, 1 < F a n ∧
    ∀ b, b ∉ fast → ∀ c, w b a = some c → c ≤ n → 1 + F b (n-c) < F a n

omit [Fintype V] in
theorem edge_identity (p q : ℕ) (F : V → ℕ → ℕ) (b : V) {c n : ℕ} (pay : c ≤ n) :
    residual p q F b (n-c) + q - (p : ℤ)*c =
      (q : ℤ) * ((1 + F b (n-c) : ℕ) : ℤ) - (p : ℤ)*n := by
  unfold residual
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub pay]
  ring

omit [Fintype V] in
theorem reduce (p q : ℕ) (sol : Solves w F) (width : Width w d) (late : d ≤ N)
    (dom : Dominates w fast F N) : Reduced w fast p q (residual p q F) N := by
  intro n hn a ha
  obtain ⟨_,bound,wit⟩ := sol a n
  obtain ⟨large,slow⟩ := dom n hn a ha
  constructor
  · intro b _ c edge
    have pay := (width b a c edge).trans (late.trans hn)
    rw [edge_identity p q F b pay]
    have le := Nat.mul_le_mul_left q (bound b c edge pay)
    apply sub_le_sub_right
    exact_mod_cast le
  · rcases wit with one | ⟨b,c,edge,pay,eq⟩
    · omega
    · have hb : b ∈ fast := by
        by_contra no
        exact (slow b no c edge pay).ne eq.symm
      refine ⟨b,hb,c,edge,?_⟩
      rw [edge_identity p q F b pay]
      unfold residual
      rw [eq]

theorem from_dominance (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (ne : fast.Nonempty) (hq : 0 < q) (cop : Nat.Coprime p q)
    (sol : Solves w F) (late : d ≤ N) (dom : Dominates w fast F N)
    (bd : Bounded fast (residual p q F) N K) : Translation fast p q F :=
  translate up width pos ne hq cop (reduce p q sol width late dom) bd

/-! ## Strict slope separation -/

/-- Each slow endpoint has its own numerator, positive denominator,
additive constant and onset. All inequalities are denominator-cleared. -/
def Slow (fast : Set V) (p q : ℕ) (F : V → ℕ → ℕ) : Prop :=
  ∀ b, b ∉ fast → ∃ r s C M : ℕ, 0 < s ∧ q*r < s*p ∧
    ∀ m, M ≤ m → s * F b m ≤ r*m+C

omit [Fintype V] in
theorem lower_nat {a : V} {n : ℕ} (lo : -(K : ℤ) ≤ residual p q F a n) :
    p*n ≤ q*F a n + K := by
  unfold residual at lo
  have h : (p : ℤ)*n ≤ (q : ℤ)*F a n + K := by omega
  exact_mod_cast h

omit [Fintype V] in
theorem slow_loses {n x y r s C : ℕ} (gap : q*r < s*p)
    (lo : p*n ≤ q*x + K) (hi : s*y ≤ r*n+C)
    (big : q*(s+C) + s*K < n) : 1+y < x := by
  by_contra no
  have small : x ≤ 1+y := by omega
  have cheap : s*x ≤ r*n+(s+C) := by
    have u := Nat.mul_le_mul_left s small
    rw [Nat.mul_add,Nat.mul_one] at u
    omega
  have bad : q*r*n+n ≤ q*r*n+(q*(s+C)+s*K) := calc
    q*r*n+n = (q*r+1)*n := by ring
    _ ≤ (s*p)*n := Nat.mul_le_mul_right n gap
    _ = s*(p*n) := Nat.mul_assoc _ _ _
    _ ≤ s*(q*x+K) := Nat.mul_le_mul_left _ lo
    _ = q*(s*x)+s*K := by ring
    _ ≤ q*(r*n+(s+C))+s*K := Nat.add_le_add_right (Nat.mul_le_mul_left _ cheap) _
    _ = q*r*n+(q*(s+C)+s*K) := by ring
  omega

theorem uniform {P : V → ℕ → Prop} (each : ∀ b, ∃ M, ∀ n, M ≤ n → P b n) :
    ∃ M, ∀ n, M ≤ n → ∀ b, P b n := by
  classical
  suffices h : ∀ S : Finset V, ∃ M, ∀ n, M ≤ n → ∀ b ∈ S, P b n by
    obtain ⟨M,hM⟩ := h Finset.univ
    exact ⟨M,fun n hn b => hM n hn b (Finset.mem_univ b)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨A,hA⟩ := each a
    refine ⟨M+A,?_⟩
    intro n hn b hb
    rcases Finset.mem_insert.mp hb with rfl | mem
    · exact hA n (by omega)
    · exact hM n (by omega) b mem

theorem dominance (hp : 0 < p) (width : Width w d)
    (lower : ∀ n, N ≤ n → ∀ a ∈ fast, -(K : ℤ) ≤ residual p q F a n)
    (slow : Slow fast p q F) :
    ∃ T, N ≤ T ∧ d ≤ T ∧ Dominates w fast F T := by
  let loses := fun b n => b ∉ fast → ∀ a ∈ fast, ∀ c, w b a = some c →
    c ≤ n → 1 + F b (n-c) < F a n
  have each : ∀ b, ∃ M, ∀ n, M ≤ n → loses b n := by
    intro b
    by_cases hb : b ∈ fast
    · exact ⟨0,fun _ _ no => (no hb).elim⟩
    obtain ⟨r,s,C,M,_,gap,bound⟩ := slow b hb
    refine ⟨N+d+M+q*(s+C)+s*K+1,?_⟩
    intro n hn _ a ha c edge _
    have le := width b a c edge
    have h := (bound (n-c) (by omega)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left r (Nat.sub_le n c)) C)
    exact slow_loses gap (lower_nat (lower n (by omega) a ha)) h (by omega)
  obtain ⟨B,hB⟩ := uniform each
  refine ⟨N+d+B+q+K+1,by omega,by omega,?_⟩
  intro n hn a ha
  refine ⟨?_,fun b hb c edge pay => hB n (by omega) b hb a ha c edge pay⟩
  by_contra no
  have le : F a n ≤ 1 := by omega
  have u := Nat.mul_le_mul_left q le
  have v : 1*n ≤ p*n := Nat.mul_le_mul_right n hp
  rw [Nat.one_mul] at v
  rw [Nat.mul_one] at u
  have lo := lower_nat (lower n (by omega) a ha)
  omega

/-- Recurrence conditional on the supplied endpoint growth estimates. -/
theorem actual (up : Ranked w rank) (width : Width w d) (pos : 0 < d)
    (ne : fast.Nonempty) (hp : 0 < p) (hq : 0 < q) (cop : Nat.Coprime p q)
    (bd : Bounded fast (residual p q (Ba w)) N K) (slow : Slow fast p q (Ba w)) :
    Translation fast p q (Ba w) := by
  obtain ⟨T,late,fit,dom⟩ := dominance hp width
    (N := N) (K := K) (fun n hn a ha => (bd n hn a ha).1) slow
  exact from_dominance up width pos ne hq cop (recurrence w rank up) fit dom
    (K := K) (fun n hn => bd n (late.trans hn))

end P2A.FastRecurrence
