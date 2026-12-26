import P2A.Core
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! Named walks, finite path counts and the spatial ordering of scan words. -/
namespace P2A.Walks
open P2A.Core

universe u v

section Graph
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- A walk of length zero exists exactly on the diagonal. -/
def zeroEquiv (i j : V) : G.Walk i j 0 ≃ { _x : Unit // i = j } where
  toFun p := by cases p; exact ⟨(), rfl⟩
  invFun q := by obtain ⟨_, rfl⟩ := q; exact .nil _
  left_inv p := by cases p; rfl
  right_inv q := by obtain ⟨⟨⟩, rfl⟩ := q; rfl

/-- Splitting off the first edge keeps its name as well as its endpoint. -/
def stepEquiv (i j : V) (n : ℕ) :
    G.Walk i j (n + 1) ≃
      Σ h : V, {e : E // G.src e = i ∧ G.dst e = h} × G.Walk h j n where
  toFun p := by
    cases p with
    | cons e t => exact ⟨G.dst e, ⟨e, rfl, rfl⟩, t⟩
  invFun q := by
    rcases q with ⟨h, ⟨e, rfl, rfl⟩, t⟩
    exact .cons e t
  left_inv p := by cases p; rfl
  right_inv q := by
    rcases q with ⟨h, ⟨e, rfl, rfl⟩, t⟩
    rfl

variable [DecidableEq V]

/-- Explicit enumeration, kept local to consumers that choose it. -/
def walkEnum (n : ℕ) (i j : V) : Fintype (G.Walk i j n) :=
  match n with
  | 0 => Fintype.ofEquiv _ (zeroEquiv G i j).symm
  | n+1 =>
    letI : ∀ h : V, Fintype (G.Walk h j n) := fun h => walkEnum n h j
    Fintype.ofEquiv _ (stepEquiv G i j n).symm

attribute [local instance] walkEnum

theorem pow_apply (n : ℕ) (i j : V) :
    (G.adj ^ n) i j = Fintype.card (G.Walk i j n) := by
  induction n generalizing i with
  | zero =>
    rw [Fintype.card_congr (zeroEquiv G i j), Fintype.card_subtype, pow_zero,
      Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.card_congr (stepEquiv G i j n),
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.card_prod, Fintype.card_subtype, ih]
    rfl

/-- The starting vertex remains marked. Only closed walks contribute. -/
theorem trace_pow (n : ℕ) :
    Matrix.trace (G.adj ^ n) = Fintype.card (Σ i, G.Walk i i n) := by
  rw [Matrix.trace, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ => pow_apply G n i i

end Graph

section Orientation
variable {A : Type u} {k : ScanLength}

/-- Spatial word ordered from left to right to a scan beginning on its right. -/
def reverseWord (w : Word A k) : Word A k := fun i => w i.rev

theorem reverseWord_involutive :
    Function.Involutive (reverseWord (A := A) (k := k)) := by
  intro w
  funext i
  simp [reverseWord]

/-- The reflected word has the reversed list of labels, also for length zero. -/
theorem ofFn_reverseWord (w : Word A k) :
    List.ofFn (reverseWord w) = (List.ofFn w).reverse := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  unfold reverseWord
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]
  omega

theorem run_reverse {S : Type v} [Fintype S] [Fintype A] (m : Machine S A)
    (s : S) (w : Word A k) :
    m.run s (reverseWord w) = (List.ofFn w).reverse.foldl m.step s := by
  exact congrArg (fun l => List.foldl m.step s l) (ofFn_reverseWord w)

end Orientation

section Counting

/-- Apply the counting matrix by summing one contribution per edge name. -/
theorem outgoing {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (i : V) (f : V → ℕ) :
    (∑ j, G.adj i j * f j) = ∑ e, if G.src e = i then f (G.dst e) else 0 := by
  have h (j : V) :
      G.adj i j * f j = ∑ e, if G.src e = i ∧ G.dst e = j then f j else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rfl
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : G.src e = i <;> simp [he]

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] [DecidableEq S]
  (m : Machine S A)

/-- Count distinguishing continuations for any two initial states. -/
def distinguish (n : ℕ) (s t : S) : ℕ :=
  ∑ w : Word A ⟨n⟩, if m.run s w ≠ m.run t w then 1 else 0

theorem distinguish_step (n : ℕ) (s t : S) :
    distinguish m (n+1) s t =
      ∑ a, distinguish m n (m.step s a) (m.step t a) := by
  unfold distinguish
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  change (if m.run (k := ⟨n+1⟩) s (Fin.cons a w) ≠
      m.run (k := ⟨n+1⟩) t (Fin.cons a w) then 1 else 0) = _
  simp [Machine.run, List.ofFn_succ]

/-- Fixing the ordered starting pair counts words that keep those tracks distinct. -/
theorem row_count (n : ℕ) (p : Pair S) :
    (∑ q, (m.pairGraph.adj ^ n) p q) = distinguish m n p.val.1 p.val.2 := by
  induction n generalizing p with
  | zero =>
    simp [Matrix.one_apply, distinguish, Machine.run, p.property]
  | succ n ih =>
    rw [pow_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]
    rw [outgoing, distinguish_step]
    let F : Pair S × A → ℕ := fun x =>
      if x.1 = p then distinguish m n (m.step x.1.val.1 x.2) (m.step x.1.val.2 x.2) else 0
    trans ∑ x, F x
    · apply Fintype.sum_of_injective (fun e : m.Edge => e.val) Subtype.val_injective
      · intro x hx
        have hh : m.step x.1.val.1 x.2 = m.step x.1.val.2 x.2 := by
          by_contra ne
          exact hx ⟨⟨x, ne⟩, rfl⟩
        simp [F, hh, distinguish]
      · intro e
        rfl
    · rw [Fintype.sum_prod_type]
      simp [F]

theorem pair_count :
    Fintype.card (Pair S) = Fintype.card S * (Fintype.card S - 1) := by
  unfold Pair
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have inner (s : S) : (∑ t : S, if s ≠ t then 1 else 0 : ℕ) = Fintype.card S - 1 := by
    rw [← Finset.card_filter]
    have h : (Finset.univ.filter fun t => s ≠ t) = Finset.univ.erase s := by
      ext t
      simp [ne_comm]
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp only [inner, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Total paths, with both endpoints free, compared to nonreset words. -/
theorem path_bounds (k : ScanLength) :
    2 * m.nonresetCount k ≤ (∑ p, ∑ q, (m.pairGraph.adj ^ k.val) p q) ∧
    (∑ p, ∑ q, (m.pairGraph.adj ^ k.val) p q) ≤
      Fintype.card S * (Fintype.card S - 1) * m.nonresetCount k := by
  classical
  let surv (w : Word A k) := Finset.univ.filter (fun p : Pair S =>
    m.run p.val.1 w ≠ m.run p.val.2 w)
  let bad := Finset.univ.filter (fun w : Word A k => ¬m.resets w)
  have total : (∑ p, ∑ q, (m.pairGraph.adj ^ k.val) p q) =
      ∑ w ∈ bad, (surv w).card := by
    simp_rw [row_count, distinguish]
    rw [Finset.sum_comm]
    unfold bad
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : m.resets w
    · rw [if_neg (not_not.mpr hw)]
      exact Finset.sum_eq_zero fun p _ => if_neg (not_not.mpr (hw _ _))
    · rw [if_pos hw]
      unfold surv
      rw [Finset.card_filter]
  have lower (w) (h : w ∈ bad) : 2 ≤ (surv w).card := by
    have hn := (Finset.mem_filter.mp h).2
    unfold Machine.resets at hn
    obtain ⟨s, h⟩ := not_forall.mp hn
    obtain ⟨t, ne⟩ := not_forall.mp h
    have st : s ≠ t := fun eq => ne (congrArg (fun x => m.run x w) eq)
    apply Finset.one_lt_card.mpr
    refine ⟨⟨(s,t), st⟩, ?_, ⟨(t,s), st.symm⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm ne⟩
    · exact fun eq => st (congrArg (fun p : Pair S => p.val.1) eq)
  have upper (w) (_ : w ∈ bad) :
      (surv w).card ≤ Fintype.card S * (Fintype.card S - 1) := by
    rw [← pair_count (S := S)]
    exact Finset.card_le_univ _
  rw [total]
  change 2 * bad.card ≤ _ ∧ _ ≤ _ * bad.card
  constructor
  · simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm bad.card] using
      (Finset.sum_le_sum lower)
  · simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm bad.card] using
      (Finset.sum_le_sum upper)

end Counting

end P2A.Walks
