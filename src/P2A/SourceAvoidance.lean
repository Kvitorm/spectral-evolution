import P2A.LanguagePresentation
import P2A.DepthRigidity
import P2A.ParryCut

/- Source block bounds for a fixed positive depth. Spatial words are
written in increasing coordinates. Scan composition runs from the right. -/
namespace P2A.SourceAvoidance

open P2A.Core P2A.Walks P2A.SoficPresentation P2A.SpatialDetection
open P2A.BlockEntropyLimit P2A.CriticalLift P2A.LanguagePresentation
open MeasureTheory Filter
open scoped Classical ENat

universe u v w s p q

variable {A : Type w} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
local notation "M" => (Iterate.scan f t ht)

/-- Spatial list action on the full declared boundary. -/
def act (l : List A) (x : f.Boundary t) : f.Boundary t :=
  l.reverse.foldl (Machine.step M) x

theorem append (l r : List A) (x : f.Boundary t) :
    act f t ht (l ++ r) x = act f t ht l (act f t ht r x) := by
  simp only [act, List.reverse_append, List.foldl_append]

def reset (k : ℕ) (w : Word A ⟨k⟩) : Prop := Machine.resets M (reverseWord w)

theorem action_iff {k : ℕ} (w : Word A ⟨k⟩) :
    reset f t ht k w ↔ ∀ x y, act f t ht (List.ofFn w) x = act f t ht (List.ofFn w) y := by
  simp only [reset, Machine.resets, Machine.run, ofFn_reverseWord, act]

theorem extensions {k : ℕ} {w : Word A ⟨k⟩} (h : reset f t ht k w)
    (l r : List A) (x y : f.Boundary t) :
    act f t ht (l ++ List.ofFn w ++ r) x = act f t ht (l ++ List.ofFn w ++ r) y := by
  simp only [append]
  exact congrArg (act f t ht l) ((action_iff f t ht w).mp h _ _)

theorem contained {k n : ℕ} {w : Word A ⟨k⟩} {b : Word A ⟨n⟩}
    (h : reset f t ht k w) (sub : List.IsInfix (List.ofFn w) (List.ofFn b)) :
    reset f t ht n b := by
  obtain ⟨l, r, e⟩ := sub
  apply (action_iff f t ht b).mpr
  intro x y
  rw [← e]
  simpa only [List.append_assoc] using extensions f t ht h l r x y

/-- With positive span and depth, reading nothing leaves distinct states. -/
theorem empty_fails (w : Word A ⟨0⟩) : ¬ reset f t ht 0 w := by
  obtain ⟨a, _, b, _, ne⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset A).card from f.alphabet)
  intro h
  have e := (action_iff f t ht w).mp h (fun _ => a) (fun _ => b)
  have nil : List.ofFn w = [] := List.eq_nil_of_length_eq_zero (by simp)
  rw [nil] at e
  exact ne (congrFun e ⟨0, Nat.mul_pos f.positive ht⟩)

variable {Ω : Type s} (z : Ω → Line A) (m : ℤ)
local notation "R" => (reset f t ht)
local notation "S" => (SourceTail.wait z m R)

/-- Increasing the length at the same cut extends the spatial right end. -/
theorem persists (x : Ω) (i j : ℕ) (_hi : 0 < i) (hij : i ≤ j)
    (h : R i (SourceTail.block z m i x)) : R j (SourceTail.block z m j x) := by
  let l := List.ofFn (SourceTail.block z m j x)
  have e : l.take i = List.ofFn (SourceTail.block z m i x) := by
    apply List.ext_getElem
    · simp [l, Nat.min_eq_left hij]
    intro a ha hb
    rw [List.getElem_take]
    simp [l, SourceTail.block]
  apply contained f t ht h
  refine ⟨[], l.drop i, ?_⟩
  rw [List.nil_append, ← e]
  exact List.take_append_drop i l

theorem failure_iff (x : Ω) (k : ℕ) :
    (k : ℕ∞) < S x ↔ ¬ R k (SourceTail.block z m k x) := by
  rw [← not_le, SourceTail.wait_le_iff (persists f t ht z m)]
  cases k with
  | zero => simp [empty_fails f t ht]
  | succ n => simp

variable {Z : Set (Line A)}

section Source
variable [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
local notation "Q" => (Iterate.Q f t ht)
local notation "Q₁" => (Iterate.Q f ⟨1⟩ one_pos)

/-- No probability premise enters the extraction. -/
theorem witness (hs : IrreducibleSofic.{u,v,w} Z)
    (hp : 0 < rho Q₁) (he : Real.log (rho Q₁) ≤ entropy Z)
    (outside : ¬ ∃ D, Critical Q D ∧ Z = outShift f t ht D) :
    ∃ n : ℕ, 0 < n ∧ ∃ w ∈ Collar.language n Z, R n w := by
  by_contra hn
  apply outside
  apply (DepthRigidity.reset_equivalence f t ht hs hp he).1.mpr
  intro n w hw hr
  cases n with
  | zero => exact empty_fails f t ht w hr
  | succ i => exact hn ⟨i+1, Nat.succ_pos i, w, hw, hr⟩

end Source

/-- Count finite failing blocks themselves, even when they have no
infinite continuation which keeps failing. -/
noncomputable def failures (Z : Set (Line A)) (k : ℕ) : Finset (Word A ⟨k⟩) :=
  Finset.univ.filter fun w => w ∈ Collar.language k Z ∧ ¬ R k w

theorem mem_failures {k : ℕ} (w : Word A ⟨k⟩) :
    w ∈ failures f t ht Z k ↔ w ∈ Collar.language k Z ∧ ¬ R k w := by
  simp only [failures, Finset.mem_filter, Finset.mem_univ, true_and]

theorem avoids {n : ℕ} {u : Word A ⟨n⟩} (hu : R n u) {k : ℕ}
    {w : Word A ⟨k⟩} (hw : w ∈ failures f t ht Z k) : w ∈ avoiders Z u k := by
  obtain ⟨had, hn⟩ := (mem_failures f t ht w).mp hw
  exact ⟨had, fun e => hn (contained f t ht hu e)⟩

theorem count_le {n : ℕ} {u : Word A ⟨n⟩} (hu : R n u) (k : ℕ) :
    (failures f t ht Z k).card ≤ Nat.card (avoiders Z u k) := by
  let g : ↥(failures f t ht Z k) → ↥(avoiders Z u k) :=
    fun w => ⟨w.val, avoids f t ht hu w.property⟩
  have inj : Function.Injective g := by
    intro a b e
    have eq := congrArg (fun y : ↥(avoiders Z u k) => y.val) e
    exact Subtype.ext eq
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_le_of_injective g inj

variable [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
local notation "Q" => (Iterate.Q f t ht)
local notation "Q₁" => (Iterate.Q f ⟨1⟩ one_pos)

theorem count_bound (hs : IrreducibleSofic.{u,v,w} Z)
    (hp : 0 < rho Q₁) (he : Real.log (rho Q₁) ≤ entropy Z)
    (outside : ¬ ∃ D, Critical Q D ∧ Z = outShift f t ht D) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧
      ∀ k, ((failures f t ht Z k).card : ℝ) ≤ C * θ ^ k := by
  obtain ⟨n, hn, u, had, hu⟩ := witness f t ht hs hp he outside
  obtain ⟨C, θ, hc, hθ, gap, bound⟩ := avoidance hs u hn had
  exact ⟨C, θ, hc, hθ, gap, fun k =>
    (Nat.cast_le.mpr (count_le f t ht (Z := Z) hu k)).trans (bound k)⟩

section Probability
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At one specified cut. Only admissible positive lengths are needed. -/
def Cut (μ : Measure Ω) (Z : Set (Line A)) (K : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ w ∈ Collar.language k Z,
    μ.real {x | SourceTail.block z m k x = w} ≤ K * Real.exp (-(k : ℝ) * entropy Z)

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
/-- A one-letter cover pays for the zero-length tail, independently of the cut. -/
theorem normalize {K : ℝ} (hne : Z.Nonempty) (cut : Cut z m μ Z K)
    (support : ∀ᵐ x ∂μ, z x ∈ Z) :
    0 ≤ K ∧ 1 ≤ (Nat.card (Collar.language 1 Z) : ℝ) * Real.exp (-entropy Z) * K := by
  classical
  obtain ⟨y, hy⟩ := hne
  have hK : 0 ≤ K := by
    have nn := measureReal_nonneg.trans (cut 1 one_pos _ ⟨y, hy, m, rfl⟩)
    exact nonneg_of_mul_nonneg_left nn (Real.exp_pos _)
  refine ⟨hK, ?_⟩
  let words := (Collar.language 1 Z).toFinset
  have cov : ∀ᵐ x ∂μ, x ∈ (Set.univ : Set Ω) → ∃ w ∈ words,
      x ∈ {a | SourceTail.block z m 1 a = w} := by
    filter_upwards [support] with x hx
    intro _
    exact ⟨SourceTail.block z m 1 x, Set.mem_toFinset.mpr ⟨z x, hx, m, rfl⟩, rfl⟩
  have bd := SourceTail.cylinder_bound (μ := μ) (k := 1) (h := entropy Z)
    (C := (words.card : ℝ)) (θ := 1) Set.univ
    (fun w => {a | SourceTail.block z m 1 a = w}) words hK cov
    (by simp) (fun w hw => cut 1 one_pos w (Set.mem_toFinset.mp hw))
  have ec : words.card = Nat.card (Collar.language 1 Z) := by
    rw [Nat.card_eq_fintype_card]
    exact Set.toFinset_card _
  rw [measureReal_univ_eq_one, ec, one_mul, pow_one, mul_right_comm] at bd
  exact bd

/-- The wait is positive by definition and may initially take value infinity.
The last clause gives a pointwise bound when the failing language runs out. -/
def Estimate (μ : Measure Ω) (Z : Set (Line A)) (K C θ : ℝ) : Prop :=
  μ.real {x | (0 : ℕ∞) < S x} = 1 ∧
  (∀ k : ℕ, μ.real {x | (k : ℕ∞) < S x} ≤ C * K * (θ * Real.exp (-entropy Z)) ^ k) ∧
  (∀ᵐ x ∂μ, S x ≠ ⊤) ∧ Summable (fun k : ℕ => μ.real {x | (k : ℕ∞) < S x}) ∧
  (∀ n : ℕ, MeasurableSet {x | S x = ↑(n+1 : ℕ)}) ∧
  HasSum (fun n : ℕ => μ.real {x | S x = ↑(n+1 : ℕ)}) 1 ∧
  (∀ a : ℝ, 0 < a → a < entropy Z - Real.log θ →
    Summable (fun n : ℕ => Real.exp (a * ((n : ℝ) + 1)) * μ.real {x | S x = ↑(n+1 : ℕ)})) ∧
  (∀ L : ℕ, 0 < L → failures f t ht Z L = ∅ → ∀ x, z x ∈ Z → S x ≤ (L : ℕ∞))

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] [IsProbabilityMeasure μ] in
theorem moment {K C θ : ℝ} (hθ : 0 < θ) (gap : θ < Real.exp (entropy Z))
    (est : Estimate f t ht z m μ Z K C θ) :
    ∃ a : ℝ, 0 < a ∧ Summable (fun n : ℕ =>
      Real.exp (a * ((n : ℝ) + 1)) * μ.real {x | S x = ↑(n+1 : ℕ)}) := by
  obtain ⟨a, ha, lt⟩ := exists_between (sub_pos.mpr ((Real.log_lt_iff_lt_exp hθ).mpr gap))
  exact ⟨a, ha, est.2.2.2.2.2.2.1 a ha lt⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Same constants for every cut and every allowed cylinder constant.
No stationarity or path law is required. -/
theorem source (hs : IrreducibleSofic.{u,v,w} Z)
    (hp : 0 < rho Q₁) (he : Real.log (rho Q₁) ≤ entropy Z)
    (outside : ¬ ∃ D, Critical Q D ∧ Z = outShift f t ht D)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ Z) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧
      ∀ (d : ℤ) (K : ℝ), Cut z d μ Z K → Estimate f t ht z d μ Z K C θ := by
  obtain ⟨B, θ, hb, hθ, gap, cnt⟩ := count_bound f t ht hs hp he outside
  let D := (Nat.card (Collar.language 1 Z) : ℝ) * Real.exp (-entropy Z)
  let C := max B D
  have le : B ≤ C := le_max_left _ _
  refine ⟨C, θ, hb.trans_le le, hθ, gap, ?_⟩
  intro d K cut
  obtain ⟨hk, one⟩ := normalize z d hs.nonempty cut support
  let adm : ∀ k : ℕ, Word A ⟨k⟩ → Prop := fun k w => w ∈ Collar.language k Z
  have supp : ∀ k : ℕ, 0 < k → ∀ᵐ x ∂μ, adm k (SourceTail.block z d k x) :=
    fun _ _ => support.mono fun x hx => ⟨z x, hx, d, rfl⟩
  have miss : ∀ k : ℕ, 0 < k → ∀ w, adm k w → ¬ R k w → w ∈ failures f t ht Z k :=
    fun _ _ w hw hn => (mem_failures f t ht w).mpr ⟨hw, hn⟩
  have count : ∀ k : ℕ, 0 < k → ((failures f t ht Z k).card : ℝ) ≤ C * θ ^ k :=
    fun k _ => (cnt k).trans (mul_le_mul_of_nonneg_right le (pow_nonneg hθ.le k))
  obtain ⟨zero, tail, fin, sm, levels, mass, moments, _⟩ :=
    SourceTail.source_tail (h := entropy Z) obs (persists f t ht z d) supp miss hk hθ gap
      count (fun k pos w hw => cut k pos w ((mem_failures f t ht w).mp hw).1)
  refine ⟨zero, ?_, fin, sm, levels, mass, moments, ?_⟩
  · intro k
    cases k with
    | zero =>
      rw [pow_zero, mul_one]
      exact zero.le.trans (one.trans (mul_le_mul_of_nonneg_right (le_max_right B D) hk))
    | succ k => exact tail _ (Nat.succ_pos k)
  · intro L pos empty x hx
    exact SourceTail.cutoff (persist := persists f t ht z d) miss pos empty
      (x := x) ⟨z x, hx, d, rfl⟩

/-- Optional application. Named marginals and the radius identification
enter only in this application. -/
theorem parry {V : Type p} {E : Type q} [Fintype V] [Fintype E] [Nonempty V]
    {G : Graph V E} {label : E → A} {l r : V → ℝ} {L : ℝ} {B : ℕ}
    (hs : IrreducibleSofic.{u,v,w} Z)
    (hp : 0 < rho Q₁) (he : Real.log (rho Q₁) ≤ entropy Z)
    (outside : ¬ ∃ D, Critical Q D ∧ Z = outShift f t ht D)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ Z)
    (hL : 0 < L) (hl : ∀ i, 0 < l i) (hr : ∀ i, 0 < r i) (hb : 0 < B)
    (law : ParryCut.NamedLaw G label l r L B μ z) (ident : Real.log L = entropy Z) :
    ∃ a b : V, ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧
      0 < (B : ℝ) * (l a * r b) ∧
      ∀ d : ℤ, Cut z d μ Z ((B : ℝ) * (l a * r b)) ∧
        Estimate f t ht z d μ Z ((B : ℝ) * (l a * r b)) C θ ∧
        Tendsto (fun k : ℕ => ParryCut.entropy (fun w : Word A ⟨k⟩ =>
          μ.real {x | SourceTail.block z d k x = w}) / (k : ℝ)) atTop (nhds (entropy Z)) := by
  obtain ⟨a, b, pos, cyl, rate⟩ := ParryCut.source_law hL hl hr hb law
  obtain ⟨C, θ, hc, hθ, gap, est⟩ := source f t ht z hs hp he outside obs support
  rw [ident] at cyl rate
  refine ⟨a, b, C, θ, hc, hθ, gap, pos, fun d => ?_⟩
  have cut : Cut z d μ Z ((B : ℝ) * (l a * r b)) :=
    fun k hk w _ => cyl d k hk w
  exact ⟨cut, est d _ cut, rate d⟩

end Probability

end P2A.SourceAvoidance
