import P2A.ParryCut
import P2A.LanguagePresentation

/- A stationary per-edge process is supplied. Named walk probabilities
are derived, with scan and spatial time kept separate. -/
namespace P2A.ProjectedParry

open P2A.Core P2A.TwoSidedLabels P2A.Walks P2A.ParryCut
open P2A.CriticalLift MeasureTheory Filter Finset
open scoped Classical
attribute [local instance] P2A.Walks.walkEnum
universe u v w s

variable {V : Type u} {E : Type v} {A : Type w} {Ω : Type s}
    [Fintype V] [Fintype E] (G : Graph V E) (label : E → A)
    (p : Ω → BiPath G)

/-- History just before scan time m, most recent named edge first. -/
def past : ℤ → List E → Set Ω
  | _, [] => Set.univ
  | m, e :: es => past (m-1) es ∩ {x | (p x).val (m-1) = e}

def vertex (m : ℤ) (i : V) : Set Ω := {x | G.src ((p x).val m) = i}

def scanLine (x : Ω) : Line A := fun m => label ((p x).val m)

def output (x : Ω) : Line A := spatial G label (p x)

theorem supported (x : Ω) : output G label p x ∈ presented G label :=
  ⟨p x, rfl⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} {l r : V → ℝ} {L : ℝ}

/-- Compatibility is built into BiPath. The initial marginal holds at
each integer cut. The last clause is the one-edge Markov rule on cylinders. -/
def Process (μ : Measure Ω) (l r : V → ℝ) (L : ℝ) : Prop :=
  (∀ m i, MeasurableSet (vertex G p m i)) ∧
  (∀ (m : ℤ) (e : E), MeasurableSet {x | (p x).val m = e}) ∧
  (∀ m i, μ.real (vertex G p m i) = l i * r i) ∧
  ∀ (m : ℤ) (h : List E) (e : E),
    μ.real (past G p m h ∩ {x | (p x).val m = e}) =
      μ.real (past G p m h ∩ vertex G p m (G.src e)) * transition G r L e

theorem null_history (law : Process G p μ l r L) (m : ℤ) (h : List E) (e : E)
    (hz : μ.real (past G p m h ∩ vertex G p m (G.src e)) = 0) :
    μ.real (past G p m h ∩ {x | (p x).val m = e}) = 0 := by
  rw [law.2.2.2 m h e, hz, zero_mul]

/-- Parallel edges are distinct alternatives, with identical probabilities
given the same source and destination. -/
theorem parallel (law : Process G p μ l r L) (m : ℤ) (h : List E) (a b : E)
    (hs : G.src a = G.src b) (hd : G.dst a = G.dst b) :
    μ.real (past G p m h ∩ {x | (p x).val m = a}) =
    μ.real (past G p m h ∩ {x | (p x).val m = b}) := by
  rw [law.2.2.2 m h a, law.2.2.2 m h b]
  simp only [transition, hs, hd]

variable {i j : V} {n : ℕ}

/-- Even a length-zero walk specifies its initial vertex. -/
def event (m : ℤ) (q : G.Walk i j n) : Set Ω :=
  vertex G p m i ∩ {x | ∀ a : Fin n,
    (p x).val (m + a.val) = LabelCounts.read G id q a}

theorem split_event (m : ℤ) (e : E) (q : G.Walk (G.dst e) j n) :
    event G p m (.cons e q) =
    {x | (p x).val m = e} ∩ event G p (m+1) q := by
  ext x
  constructor
  · rintro ⟨_, h⟩
    have eq : (p x).val m = e := by
      simpa only [Fin.val_zero, Nat.cast_zero, add_zero, LabelCounts.read, Fin.cons_zero, id]
        using h 0
    refine ⟨eq, ((p x).property m).symm.trans (congrArg G.dst eq), ?_⟩
    intro a
    have v := h a.succ
    rw [LabelCounts.read, Fin.cons_succ] at v
    rw [show m + 1 + (a.val : ℤ) = m + (a.succ.val : ℤ) by
        have hs : a.succ.val = a.val + 1 := rfl
        omega]
    exact v
  · rintro ⟨he, _, h⟩
    refine ⟨congrArg G.src he, ?_⟩
    intro a
    cases a using Fin.cases with
    | zero => simpa only [Fin.val_zero, Nat.cast_zero, add_zero, LabelCounts.read,
        Fin.cons_zero, id] using he
    | succ a =>
      rw [LabelCounts.read, Fin.cons_succ]
      rw [show m + (a.succ.val : ℤ) = m + 1 + (a.val : ℤ) by
        have hs : a.succ.val = a.val + 1 := rfl
        omega]
      exact h a

theorem history_mass (law : Process G p μ l r L) (q : G.Walk i j n)
    (m : ℤ) (h : List E) :
    μ.real (past G p m h ∩ event G p m q) =
      μ.real (past G p m h ∩ vertex G p m i) * steps r L q := by
  induction q generalizing m h with
  | nil i =>
    have he : event G p m (.nil i) = vertex G p m i := by
      ext x
      exact ⟨fun a => a.1, fun a => ⟨a, fun k => Fin.elim0 k⟩⟩
    rw [he, steps, mul_one]
  | cons e q ih =>
    have next : past G p (m+1) (e :: h) =
        past G p m h ∩ {x | (p x).val m = e} := by
      rw [past, add_sub_cancel_right]
    have sub : past G p (m+1) (e :: h) ⊆ vertex G p (m+1) (G.dst e) := by
      rw [next]
      intro x hx
      exact ((p x).property m).symm.trans (congrArg G.dst hx.2)
    rw [split_event, ← Set.inter_assoc, ← next, ih, Set.inter_eq_self_of_subset_left sub,
      next, law.2.2.2, steps, mul_assoc]

theorem path_mass (law : Process G p μ l r L) (m : ℤ) (q : G.Walk i j n) :
    μ.real (event G p m q) = (l i * r i) * steps r L q := by
  simpa only [past, Set.univ_inter, law.2.2.1] using history_mass G p law q m []

theorem endpoint_mass (law : Process G p μ l r L) (hp : 0 < L) (hr : ∀ a, 0 < r a)
    (m : ℤ) (q : G.Walk i j n) :
    μ.real (event G p m q) = l i * r j / L ^ n :=
  (path_mass G p law m q).trans (telescope hp hr l q)

theorem measurable_event (law : Process G p μ l r L) (m : ℤ) (q : G.Walk i j n) :
    MeasurableSet (event G p m q) := by
  induction q generalizing m with
  | nil i =>
    have he : event G p m (.nil i) = vertex G p m i := by
      ext x
      exact ⟨fun a => a.1, fun a => ⟨a, fun k => Fin.elim0 k⟩⟩
    rw [he]
    exact law.1 _ _
  | cons e q ih =>
    rw [split_event]
    exact (law.2.1 m e).inter (ih _)

/-- Choose a walk reading the actual edge names. Its source and its
edge word uniquely determine the resulting path, even for parallel edges. -/
noncomputable def sample (m : ℤ) (k : ℕ) (x : Ω) : LabelCounts.Path G k :=
  ⟨_, _, Classical.choose (segment G (p x) m k)⟩

omit [MeasurableSpace Ω] in
theorem edge_word (m : ℤ) (k : ℕ) (x : Ω) (a : Fin k) :
    LabelCounts.word G id (sample G p m k x) a = (p x).val (m + a.val) :=
  Classical.choose_spec (segment G (p x) m k) a

theorem atom (m : ℤ) (q : LabelCounts.Path G n) :
    {x | sample G p m n x = q} = event G p m q.2.2 := by
  ext x
  change sample G p m n x = q ↔ _
  constructor
  · intro eq
    subst q
    exact ⟨rfl, fun a => (edge_word G p m n x a).symm⟩
  · intro h
    apply LabelCounts.path_unique G id (fun _ _ _ he => he) (sample G p m n x) q h.1
    exact funext fun a => (edge_word G p m n x a).trans (h.2 a)

theorem spell_read (q : G.Walk i j n) :
    spell label q = LabelCounts.read G label q := by
  induction q with
  | nil i => rfl
  | cons e q ih => rw [spell, LabelCounts.read, ih]

theorem projection (m : ℤ) (k : ℕ) (x : Ω) :
    SourceTail.block (scanLine G label p) m k x =
      spell label (sample G p m k x).2.2 := by
  rw [spell_read]
  funext a
  rw [read_names]
  exact congrArg label (edge_word G p m k x a).symm

/-- For a length k spatial interval its last letter is read first. -/
theorem reverse_block (m : ℤ) (k : ℕ) (x : Ω) :
    SourceTail.block (output G label p) m k x =
      reverseWord (SourceTail.block (scanLine G label p) (1-m-k) k x) := by
  funext a
  change label ((p x).val (-(m + a.val))) =
    label ((p x).val (1 - m - k + a.rev.val))
  rw [show -(m + (a.val : ℤ)) = 1 - m - k + (a.rev.val : ℤ) by
    have ha : a.val < k := a.isLt
    have e : a.rev.val = k - (a.val + 1) := rfl
    omega]

variable [DecidableEq V] [DecidableEq A] {B : ℕ}

noncomputable def fiber (k : ℕ) (a : Word A ⟨k⟩) : Finset (LabelCounts.Path G k) :=
  univ.filter fun q => LabelCounts.word G label q = a

theorem mem_fiber (a : Word A ⟨n⟩) (q : LabelCounts.Path G n) :
    q ∈ fiber G label n a ↔ spell label q.2.2 = a := by
  simp only [fiber, mem_filter, mem_univ, true_and, spell_read, LabelCounts.word]

theorem fiber_bound (cap : LabelCounts.BoundedBy G label B) (k : ℕ) (a : Word A ⟨k⟩) :
    (fiber G label k a).card ≤ B := cap k a

theorem named (law : Process G p μ l r L) (cap : LabelCounts.BoundedBy G label B) :
    NamedLaw G label l r L B μ (scanLine G label p) := by
  intro m k _
  refine ⟨sample G p m k, fiber G label k, ?_, ?_, projection G label p m k,
    mem_fiber G label, fiber_bound G label cap k⟩
  · intro q
    rw [atom]
    exact measurable_event G p law m _
  · intro q
    rw [atom]
    exact path_mass G p law m _

variable [IsProbabilityMeasure μ]

/-- The sum on the right is independent of the start time. -/
theorem cylinder_sum (law : Process G p μ l r L) (m : ℤ) (a : Word A ⟨n⟩) :
    μ.real {x | SourceTail.block (scanLine G label p) m n x = a} =
      ∑ q ∈ fiber G label n a, (l q.1 * r q.1) * steps r L q.2.2 := by
  have meas (q : LabelCounts.Path G n) : MeasurableSet {x | sample G p m n x = q} := by
    rw [atom]
    exact measurable_event G p law m _
  have eq : {x | SourceTail.block (scanLine G label p) m n x = a} =
      {x | sample G p m n x ∈ fiber G label n a} := by
    ext x
    simp only [Set.mem_setOf_eq, projection, mem_fiber]
  rw [eq, (partition_mass (μ := μ) (sample G p m n) meas (fiber G label n a)).2]
  apply Finset.sum_congr rfl
  intro q _
  rw [atom]
  exact path_mass G p law m _

theorem spatial_mass (law : Process G p μ l r L) (m : ℤ) (a : Word A ⟨n⟩) :
    μ.real {x | SourceTail.block (output G label p) m n x = a} =
    μ.real {x | SourceTail.block (scanLine G label p) 0 n x = reverseWord a} := by
  have eq : {x | SourceTail.block (output G label p) m n x = a} =
      {x | SourceTail.block (scanLine G label p) (1-m-n) n x = reverseWord a} := by
    ext x
    simp only [Set.mem_setOf_eq, reverse_block]
    constructor
    · intro e
      rw [← e, reverseWord_involutive _]
    · intro e
      rw [e, reverseWord_involutive _]
  rw [eq, cylinder_sum G label p law, cylinder_sum G label p law 0]

/-- A path of length zero already witnesses positivity of the cap. -/
theorem cap_pos (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B) :
    0 < B := by
  obtain ⟨a, _⟩ := hg.2
  let q : LabelCounts.Path G 0 := ⟨a, a, .nil a⟩
  apply lt_of_lt_of_le _ (fiber_bound G label cap 0 (LabelCounts.word G label q))
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

variable [Fintype A]

/-- Entropies of the same observed line at fixed positive block length. -/
noncomputable def info (μ : Measure Ω) (y : Ω → Line A) (m : ℤ) (k : ℕ) : ℝ :=
  ParryCut.entropy (fun a : Word A ⟨k⟩ => μ.real {x | SourceTail.block y m k x = a})

theorem reverse_info (law : Process G p μ l r L) (m : ℤ) (k : ℕ) :
    info μ (output G label p) m k = info μ (scanLine G label p) 0 k := by
  let rev : Word A ⟨k⟩ ≃ Word A ⟨k⟩ :=
    ⟨reverseWord, reverseWord, reverseWord_involutive, reverseWord_involutive⟩
  let mass := fun a : Word A ⟨k⟩ =>
    μ.real {x | SourceTail.block (scanLine G label p) 0 k x = a}
  unfold info ParryCut.entropy
  simp only [spatial_mass G label p law]
  exact Equiv.sum_comp rev (fun a => mass a * (-Real.log (mass a)))

variable [TopologicalSpace A] [DiscreteTopology A]
local notation "Z" => (presented G label)
local notation "H" => (BlockEntropyLimit.entropy Z)

theorem identify (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B) :
    0 < rho G ∧ Real.log (rho G) = H := by
  obtain ⟨low, eq, _⟩ := LanguagePresentation.radius_formula G label hg cap
  exact ⟨lt_of_lt_of_le zero_lt_one low, eq.symm⟩

theorem scan_law (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G)) :
    ∃ a b : V, 0 < (B : ℝ) * (l a * r b) ∧
      (∀ (m : ℤ) (k : ℕ), 0 < k → ∀ w,
        μ.real {x | SourceTail.block (scanLine G label p) m k x = w} ≤
          (B : ℝ) * (l a * r b) * Real.exp (-(k : ℝ) * H)) ∧
      ∀ m : ℤ, Tendsto (fun k : ℕ => info μ (scanLine G label p) m k / (k : ℝ))
        atTop (nhds H) := by
  letI : Nonempty V := ⟨hg.2.choose⟩
  obtain ⟨hp, he⟩ := identify G label hg cap
  rw [← he]
  exact source_law hp hl hr (cap_pos G label hg cap) (named G label p law cap)

omit [TopologicalSpace A] [DiscreteTopology A] [Fintype A] in
theorem spatial_measurable (law : Process G p μ l r L) (m : ℤ) (a : Word A ⟨n⟩) :
    MeasurableSet {x | SourceTail.block (output G label p) m n x = a} := by
  let d := 1 - m - n
  have meas (q : LabelCounts.Path G n) : MeasurableSet {x | sample G p d n x = q} := by
    rw [atom]
    exact measurable_event G p law d _
  have eq : {x | SourceTail.block (output G label p) m n x = a} =
      {x | sample G p d n x ∈ fiber G label n (reverseWord a)} := by
    ext x
    simp only [Set.mem_setOf_eq, reverse_block, mem_fiber, ← projection]
    change reverseWord (SourceTail.block (scanLine G label p) d n x) = a ↔
      SourceTail.block (scanLine G label p) d n x = reverseWord a
    constructor
    · intro e
      rw [← e, reverseWord_involutive _]
    · intro e
      rw [e, reverseWord_involutive _]
  rw [eq]
  exact (partition_mass (μ := μ) _ meas _).1

omit [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [DecidableEq V]
    [DecidableEq A] [IsProbabilityMeasure μ] in
theorem edge_mass (law : Process G p μ l r L) (hp : 0 < L) (hr : ∀ a, 0 < r a)
    (m : ℤ) (e : E) :
    μ.real {x | (p x).val (-m) = e} = l (G.src e) * r (G.dst e) / L := by
  have h := law.2.2.2 (-m) [] e
  rw [past, Set.univ_inter, Set.univ_inter, law.2.2.1] at h
  exact h.trans (one_edge hp hr l (G := G) (id : E → E) e).1

/-- The same finite constant works at all integer cuts. The orientation
change depends on length, so use stationarity of each named cylinder
before taking the fixed-cut limit. -/
theorem projected_law (hg : G.cyclic Set.univ) (cap : LabelCounts.BoundedBy G label B)
    (hl : ∀ a, 0 < l a) (hr : ∀ a, 0 < r a) (law : Process G p μ l r (rho G)) :
    (∀ x, output G label p x ∈ Z) ∧
    (∀ (m : ℤ) (k : ℕ) (w : Word A ⟨k⟩),
      MeasurableSet {x | SourceTail.block (output G label p) m k x = w}) ∧
    ∃ a b : V, 0 < (B : ℝ) * (l a * r b) ∧
      (∀ (m : ℤ) (k : ℕ), 0 < k → ∀ w,
        μ.real {x | SourceTail.block (output G label p) m k x = w} ≤
          (B : ℝ) * (l a * r b) * Real.exp (-(k : ℝ) * H)) ∧
      ∀ m : ℤ, Tendsto (fun k : ℕ => info μ (output G label p) m k / (k : ℝ))
        atTop (nhds H) := by
  obtain ⟨a, b, pos, cut, lim⟩ := scan_law G label p hg cap hl hr law
  refine ⟨supported G label p, fun m _ w => spatial_measurable G label p law m w,
    a, b, pos, ?_, ?_⟩
  · intro m k hk w
    rw [spatial_mass G label p law]
    exact cut 0 k hk _
  · intro m
    simp only [reverse_info G label p law]
    exact lim 0

end P2A.ProjectedParry
