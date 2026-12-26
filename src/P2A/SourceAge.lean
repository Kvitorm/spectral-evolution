import P2A.SourceAvoidance
import P2A.CriticalUnion

/-! Age of a critical output shift. Generations are families of shifts.
The only orbit input needed below is separation. The
critical-image theorem also derives it from no positive returns in this setting. -/
namespace P2A.SourceAge

open P2A.Core P2A.CriticalLift P2A.CriticalUnion P2A.SourceAvoidance
open P2A.SoficPresentation P2A.BlockEntropyLimit
open MeasureTheory Filter
open scoped Classical ENat
universe w s

variable {A : Type w} [Fintype A] (f : Rule A) [DecidableEq A]
    {Y U : Set (Line A)} {i j : ℕ}

local notation "O" => CriticalImage.outputs f
local notation "Q₁" => Iterate.Q f ⟨1⟩ one_pos

/-- Ordinary spatial line image, including the identity at age zero. -/
def aged (Y : Set (Line A)) (j : ℕ) := f.lineAt ⟨j⟩ '' Y

omit [DecidableEq A] in
theorem initial (Y : Set (Line A)) : aged f Y 0 = Y := Set.image_id Y

omit [DecidableEq A] in
theorem advance (Y : Set (Line A)) (j : ℕ) :
    aged f Y (j+1) = f.onLine '' aged f Y j := by
  unfold aged
  rw [Set.image_image]
  change (fun x => f.onLine^[j+1] x) '' Y = (fun x => f.onLine (f.onLine^[j] x)) '' Y
  exact congrArg (fun g => g '' Y) (Function.iterate_succ' f.onLine j)

def NoReturn : Prop :=
  ∀ Y ∈ O, ∀ j : ℕ, 0 < j → aged f Y j ∉ O

def Separated : Prop :=
  ∀ ⦃Y U : Set (Line A)⦄, Y ∈ O → U ∈ O →
    ∀ ⦃i j : ℕ⦄, i < j → aged f Y i ≠ aged f U j

theorem positive (hy : Y ∈ O) : 0 < rho Q₁ := by
  obtain ⟨_, h, _⟩ := hy
  exact h.2.1

/-- Cancel only on the relevant forward images. A merger of distinct
shifts of this entropy would force a one-step critical output. -/
theorem cancel_step (nr : NoReturn f) (hy : Y ∈ O) (hu : U ∈ O)
    (eq : aged f Y (i+1) = aged f U (j+1)) :
    aged f Y i = aged f U j := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨sy, ey⟩ := forward_properties f hy i
  obtain ⟨su, eu⟩ := forward_properties f hu j
  rw [advance, advance] at eq
  by_contra ne
  have h := CriticalImage.both f (positive f hy) sy su ey.1 eu.1 ne eq
  apply nr Y hy (i+1) (Nat.succ_pos i)
  rw [advance]
  exact CriticalImage.map_input f h.1

theorem orbit_iff : NoReturn f ↔ Separated f := by
  constructor
  · intro nr Y U hy hu i j lt
    induction i generalizing j with
    | zero =>
      intro eq
      rw [initial] at eq
      exact nr U hu j lt (eq ▸ hy)
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact fun eq => ih (Nat.lt_of_succ_lt_succ lt) (cancel_step f nr hy hu eq)
  · intro sep Y hy j hj h
    exact sep h hy hj (initial f _)

variable (t : Depth) (ht : 0 < t.val)

/-- The forward implication uses the exact depth union. The reverse
implication does not require separation. -/
theorem membership (sep : Separated f) (hy : Y ∈ O) (j : ℕ) :
    aged f Y j ∈ family f t ht ↔ j + 1 ≤ t.val := by
  constructor
  · intro h
    rw [(CriticalUnion.both f t ht).2] at h
    obtain ⟨i, hi, U, hu, eq⟩ := Set.mem_iUnion₂.mp h
    by_contra hn
    exact sep hu hy (show i < j by omega) eq
  · exact before_depth f t ht hy

theorem age (nr : NoReturn f) (hy : Y ∈ O) (j : ℕ) :
    aged f Y j ∈ family f t ht ↔ j + 1 ≤ t.val :=
  membership f t ht ((orbit_iff f).mp nr) hy j

theorem outside (sep : Separated f) (hy : Y ∈ O) (early : t.val ≤ j) :
    aged f Y j ∉ family f t ht := by
  intro h
  have late := (membership f t ht sep hy j).mp h
  omega

local notation "Z" => aged f Y j
local notation "R" => reset f t ht

section Synchronization
variable [TopologicalSpace A] [DiscreteTopology A]

theorem source_data (hy : Y ∈ O) (j : ℕ) :
    IrreducibleSofic.{w,w,w} (aged f Y j) ∧
    entropy (aged f Y j) = Real.log (rho Q₁) := by
  obtain ⟨hs, he⟩ := forward_properties f hy j
  exact ⟨hs, he.1⟩

theorem early_word (sep : Separated f) (hy : Y ∈ O) (early : t.val ≤ j) :
    ∃ n : ℕ, 0 < n ∧ ∃ w ∈ Collar.language n Z, R n w := by
  obtain ⟨hs, he⟩ := source_data f hy j
  exact witness f t ht hs (positive f hy) he.ge (outside f t ht sep hy early)

variable {Ω : Type s} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace A] [MeasurableSingletonClass A] (z : Ω → Line A)

/-- Constants C and θ work for every cut with its own K. -/
theorem synchronize (sep : Separated f) (hy : Y ∈ O) (early : t.val ≤ j)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ Z) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧
      ∀ (m : ℤ) (K : ℝ), Cut z m μ Z K → Estimate f t ht z m μ Z K C θ := by
  obtain ⟨hs, he⟩ := source_data f hy j
  exact source f t ht z hs (positive f hy) he.ge (outside f t ht sep hy early) obs support

theorem exponential (sep : Separated f) (hy : Y ∈ O) (early : t.val ≤ j)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ Z)
    (m : ℤ) {K : ℝ} (cut : Cut z m μ Z K) :
    ∃ a : ℝ, 0 < a ∧ Summable (fun n : ℕ =>
      Real.exp (a * ((n : ℝ) + 1)) *
        μ.real {x | SourceTail.wait z m R x = ↑(n+1 : ℕ)}) := by
  obtain ⟨_, _, _, hθ, gap, est⟩ := synchronize f t ht z sep hy early obs support
  exact moment f t ht z m hθ gap (est m K cut)

end Synchronization

section Determinism
omit [DecidableEq A]

def boundary (x : Line A) (m : ℤ) : f.Boundary t :=
  fun a => x (m + a.val)

theorem step (x : Line A) (m : ℤ) :
    (Iterate.scan f t ht).step (boundary f t x (m+1)) (f.lineAt t x m) =
      boundary f t x m := by
  have e : boundary f t x (m+1) = fun a => x (m + a.val + 1) := by
    funext a
    unfold boundary
    congr 1
    omega
  rw [e]
  exact Iterate.scan_line f t ht x m

/-- Apply the actual output block to the boundary at its far end. -/
theorem traverse (x : Line A) (m : ℤ) (n : ℕ) :
    act f t ht (List.ofFn (SourceTail.block id m n (f.lineAt t x)))
      (boundary f t x (m+n)) = boundary f t x m := by
  induction n generalizing m with
  | zero => simp [act]
  | succ n ih =>
    have decomp :
        List.ofFn (SourceTail.block id m (n+1) (f.lineAt t x)) =
        [f.lineAt t x m] ++ List.ofFn (SourceTail.block id (m+1) n (f.lineAt t x)) := by
      change List.ofFn (fun a : Fin (n+1) => f.lineAt t x (m + a.val)) = _
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Nat.cast_zero, add_zero, List.singleton_append]
      congr 1
      apply congrArg List.ofFn
      funext a
      change f.lineAt t x (m + ((a.val + 1 : ℕ) : ℤ)) = f.lineAt t x (m + 1 + a.val)
      congr 1
      omega
    rw [decomp, SourceAvoidance.append, show m + ((n+1 : ℕ) : ℤ) = m + 1 + n by omega,
      ih]
    exact step f t ht x m

theorem forced {x y u : Line A} (hx : f.lineAt t x = u) (hy : f.lineAt t y = u)
    (m : ℤ) {n : ℕ} (h : R n (SourceTail.block id m n u)) :
    x m = y m := by
  have e := (action_iff f t ht _).mp h (boundary f t x (m+n)) (boundary f t y (m+n))
  have ex := traverse f t ht x m n
  have ey := traverse f t ht y m n
  rw [hx] at ex
  rw [hy] at ey
  rw [ex, ey] at e
  simpa [boundary] using congrFun e ⟨0, Nat.mul_pos f.positive ht⟩

def AtCuts (u : Line A) : Prop :=
  ∀ m : ℤ, ∃ n : ℕ, 0 < n ∧ R n (SourceTail.block id m n u)

theorem unique_line {u : Line A} (h : AtCuts f t ht u) :
    ∃! x : Line A, f.lineAt t x = u := by
  obtain ⟨x, hx⟩ := (AmbiguityUnion.onto f).iterate t.val u
  refine ⟨x, hx, ?_⟩
  intro y hy
  funext m
  obtain ⟨_, _, resetHere⟩ := h m
  exact forced f t ht hy hx m resetHere

theorem finite_wait {Ω : Type s} (z : Ω → Line A) (x : Ω) (m : ℤ)
    (fin : SourceTail.wait z m R x ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ R n (SourceTail.block id m n (z x)) := by
  have aux (v : ℕ∞) (h : v ≠ ⊤) : ∃ n : ℕ, v ≤ (n : ℕ∞) := by
    induction v using ENat.recTopCoe with
    | top => exact (h rfl).elim
    | coe n => exact ⟨n, le_rfl⟩
  obtain ⟨n, le⟩ := aux _ fin
  exact ⟨n, (SourceTail.wait_le_iff (persists f t ht z m) x n).mp le⟩

end Determinism

section Typical
variable [TopologicalSpace A] [DiscreteTopology A]
    {Ω : Type s} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace A] [MeasurableSingletonClass A] (z : Ω → Line A)

theorem all_cuts (sep : Separated f) (hy : Y ∈ O) (early : t.val ≤ j)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ Z)
    (cuts : ∀ m : ℤ, ∃ K, Cut z m μ Z K) :
    ∀ᵐ x ∂μ, AtCuts f t ht (z x) := by
  obtain ⟨_, _, _, _, _, est⟩ := synchronize f t ht z sep hy early obs support
  have simultaneous : ∀ᵐ x ∂μ, ∀ m : ℤ, SourceTail.wait z m R x ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro m
    obtain ⟨K, h⟩ := cuts m
    exact (est m K h).2.2.1
  exact simultaneous.mono fun x hx m => finite_wait f t ht z x m (hx m)

include ht in
theorem typical (sep : Separated f) (hy : Y ∈ O) (early : t.val ≤ j)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ Z)
    (cuts : ∀ m : ℤ, ∃ K, Cut z m μ Z K) :
    ∀ᵐ x ∂μ, ∃! y : Line A, f.lineAt t y = z x :=
  (all_cuts f t ht z sep hy early obs support cuts).mono fun _ h => unique_line f t ht h

theorem simultaneous (sep : Separated f) (hy : Y ∈ O) (j : ℕ)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ aged f Y j)
    (cuts : ∀ m : ℤ, ∃ K, Cut z m μ (aged f Y j) K) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → n ≤ j → ∃! y : Line A, f.lineAt ⟨n⟩ y = z x := by
  apply ae_all_iff.mpr
  intro n
  by_cases h : 0 < n ∧ n ≤ j
  · exact (typical f ⟨n⟩ h.1 z sep hy h.2 obs support cuts).mono fun _ hx _ _ => hx
  · exact Eventually.of_forall fun _ hp hn => (h ⟨hp, hn⟩).elim

end Typical

/-- Late conclusions do not use separation or a law. -/
theorem late (hy : Y ∈ O) (h : j + 1 ≤ t.val) :
    (∀ u ∈ Z, ∃ x y : Line A, x ≠ y ∧ f.lineAt t x = u ∧ f.lineAt t y = u) ∧
    (∀ k : ℕ, ∀ w ∈ Collar.language k Z, ¬ R k w) := by
  have mem : Z ∈ family f t ht := before_depth f t ht hy h
  refine ⟨fun _ hu => family_ambiguous f t ht mem hu, ?_⟩
  obtain ⟨D, _, eq⟩ := mem
  rw [eq]
  exact ResetPath.internal_words f t ht D

theorem zero_age (hy : Y ∈ O) :
    Y ∈ family f t ht ∧ Y ⊆ AmbiguityUnion.ambiguous f t ∧
    (∀ k : ℕ, ∀ w ∈ Collar.language k Y, ¬ R k w) := by
  have mem : aged f Y 0 ∈ family f t ht := before_depth f t ht hy ht
  have r := late f t ht (j := 0) hy ht
  rw [initial] at mem r
  exact ⟨mem, family_ambiguous f t ht mem, r.2⟩

section Conclusion
variable [TopologicalSpace A] [DiscreteTopology A]

theorem positive_test (sep : Separated f) (hy : Y ∈ O) (j : ℕ) :
    (∃ k : ℕ, 0 < k ∧ ∃ w ∈ Collar.language k (aged f Y j), R k w) ↔ t.val ≤ j := by
  constructor
  · rintro ⟨k, _, w, hw, hr⟩
    by_contra hn
    exact (late f t ht hy (show j+1 ≤ t.val by omega)).2 k w hw hr
  · exact early_word f t ht sep hy

variable {Ω : Type s} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace A] [MeasurableSingletonClass A] (z : Ω → Line A)

/-- Conditional age theorem. No implication from asymptotic joint
additivity to the orbit premise is assumed as a proved fact. -/
theorem threshold (nr : NoReturn f) (hy : Y ∈ O) (j : ℕ)
    (obs : ∀ i, Measurable fun x => z x i) (support : ∀ᵐ x ∂μ, z x ∈ aged f Y j)
    (cuts : ∀ m : ℤ, ∃ K, Cut z m μ (aged f Y j) K) :
    (aged f Y j ∈ family f t ht ↔ j + 1 ≤ t.val) ∧
    (t.val ≤ j →
      (∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy (aged f Y j)) ∧
        ∀ (m : ℤ) (K : ℝ), Cut z m μ (aged f Y j) K →
          Estimate f t ht z m μ (aged f Y j) K C θ) ∧
      (∀ᵐ x ∂μ, ∃! y : Line A, f.lineAt t y = z x)) ∧
    (j + 1 ≤ t.val →
      (∀ u ∈ aged f Y j, ∃ x y : Line A, x ≠ y ∧ f.lineAt t x = u ∧ f.lineAt t y = u) ∧
      (∀ k : ℕ, ∀ w ∈ Collar.language k (aged f Y j), ¬ R k w)) := by
  have sep := (orbit_iff f).mp nr
  exact ⟨age f t ht nr hy j, fun h =>
    ⟨synchronize f t ht z sep hy h obs support, typical f t ht z sep hy h obs support cuts⟩,
    late f t ht hy⟩

end Conclusion

end P2A.SourceAge
