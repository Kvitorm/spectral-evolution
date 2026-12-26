import P2A.InternalAmbiguity

/-! Finite survival, consistent full-graph paths and two-sided antecedents. -/
namespace P2A.ResetPath
open P2A.Core P2A.Walks P2A.TwoSidedLabels
universe u v w

section Machine
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] (m : Machine S A)

/-- The argument of reverseWord is always in increasing spatial order. -/
def allBlocks (z : Line A) : Prop :=
  ∀ (a : ℤ) (n : ℕ), 0 < n → ¬ m.resets (reverseWord (block z a n))

variable [DecidableEq S]

private theorem realize {n : ℕ} (p : Pair S) (w : Word A ⟨n⟩)
    (h : m.run p.val.1 w ≠ m.run p.val.2 w) :
    ∃ y, ∃ q : m.pairGraph.Walk p y n, LabelCounts.read m.pairGraph m.label q = w := by
  induction n generalizing p with
  | zero =>
    exact ⟨p, .nil p, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    let u : Word A ⟨n⟩ := fun i => w i.succ
    have ht : m.run (m.step p.val.1 (w 0)) u ≠ m.run (m.step p.val.2 (w 0)) u := by
      simpa [Machine.run, List.ofFn_succ, u] using h
    have hd : m.step p.val.1 (w 0) ≠ m.step p.val.2 (w 0) :=
      fun e => ht (congrArg (fun s => m.run s u) e)
    let e : m.Edge := ⟨(p, w 0), hd⟩
    obtain ⟨y, q, hq⟩ := ih (m.pairGraph.dst e) u ht
    refine ⟨y, .cons e q, ?_⟩
    rw [LabelCounts.read, hq]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [e, Machine.label]
    · simp [u]

private theorem survive {n : ℕ} (w : Word A ⟨n⟩) (h : ¬ m.resets w) :
    ∃ x y, ∃ q : m.pairGraph.Walk x y n, LabelCounts.read m.pairGraph m.label q = w := by
  unfold Machine.resets at h
  push_neg at h
  obtain ⟨s, t, ne⟩ := h
  have st : s ≠ t := fun eq => ne (congrArg (fun a => m.run a w) eq)
  exact ⟨⟨(s,t), st⟩, realize m ⟨(s,t), st⟩ w ne⟩
end Machine

section Compact
variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (l : E → A) (z : Line A)

/-- On a finite set of times use a single walk, with one extra edge at the right
end of the scan. Padding outside the segment carries no constraints. -/
private theorem patch (h : ∀ a n, 0 < n → ∃ x y, ∃ q : G.Walk x y n,
    LabelCounts.read G l q = reverseWord (block z a n)) (s : Finset ℤ) :
    ∃ p : ℤ → E, ∀ i ∈ s, l (p i) = z (-i) ∧ G.dst (p i) = G.src (p (i+1)) := by
  let r := s.sup Int.natAbs
  let n := r + r + 2
  have hn : 0 < n := by unfold n; omega
  obtain ⟨x, y, q, hq⟩ := h (-(r : ℤ) - 1) n hn
  let names := LabelCounts.read G id q
  let p : ℤ → E := fun i =>
    if hi : (i + r).toNat < n then names ⟨_, hi⟩ else names ⟨0, hn⟩
  refine ⟨p, ?_⟩
  intro i hi
  have b : i.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) hi
  have hi₀ : (i + r).toNat < n := by unfold n; omega
  have hi₁ : (i + 1 + r).toNat < n := by unfold n; omega
  let j : Fin n := ⟨_, hi₀⟩
  let k : Fin n := ⟨_, hi₁⟩
  have a : p i = names j := dif_pos hi₀
  have c : p (i+1) = names k := dif_pos hi₁
  rw [a, c]
  constructor
  · change l (LabelCounts.read G id q j) = _
    rw [← read_names G l q j, hq]
    change z (-(r : ℤ) - 1 + j.rev.val) = z (-i)
    have jr : j.rev.val = n - (j.val + 1) := rfl
    have jv : j.val = (i+r).toNat := rfl
    apply congrArg z
    unfold n at jr
    omega
  · exact (chain G q).2.2 j k (by simp only [j, k]; omega)

/-- Compactness glues the constraints, without gluing arbitrarily chosen walks. -/
theorem presented_of_walks (h : ∀ a n, 0 < n → ∃ x y, ∃ q : G.Walk x y n,
    LabelCounts.read G l q = reverseWord (block z a n)) :
    z ∈ presented G l := by
  letI : TopologicalSpace E := ⊥
  letI : DiscreteTopology E := ⟨rfl⟩
  let U : ℤ → Set (ℤ → E) := fun i => {p |
    ¬ (l (p i) = z (-i) ∧ G.dst (p i) = G.src (p (i+1)))}
  have op (i : ℤ) : IsOpen (U i) := by
    let bad : Set (E × E) := {e | ¬ (l e.1 = z (-i) ∧ G.dst e.1 = G.src e.2)}
    have c : Continuous (fun p : ℤ → E => (p i, p (i+1))) :=
      (continuous_apply i).prodMk (continuous_apply (i+1))
    exact (isOpen_discrete bad).preimage c
  by_contra hn
  have cover : Set.univ ⊆ ⋃ i, U i := by
    intro p _
    by_contra miss
    have ok (i : ℤ) : l (p i) = z (-i) ∧ G.dst (p i) = G.src (p (i+1)) :=
      Classical.byContradiction fun e => miss (Set.mem_iUnion.mpr ⟨i, e⟩)
    apply hn
    refine ⟨⟨p, fun i => (ok i).2⟩, ?_⟩
    funext i
    change l (p (-i)) = z i
    simpa using (ok (-i)).1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  obtain ⟨p, hp⟩ := patch G l z h s
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ p))
  obtain ⟨his, bad⟩ := Set.mem_iUnion.mp hi
  exact bad (hp i his)
end Compact

section Rule
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
  [DecidableEq (f.Boundary t)]
local notation "M" => (Iterate.scan f t ht)
local notation "Q" => (Iterate.Q f t ht)

/-- All transient vertices are retained in this presentation. -/
theorem reset_path {z : Line A} (h : allBlocks M z) : z ∈ presented Q (Machine.label M) :=
  presented_of_walks Q (Machine.label M) z fun a n hn =>
    survive M _ (h a n hn)
end Rule

section Finite
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] (m : Machine S A)
  [DecidableEq S]

/-- Even the terminal ordered pair is determined by running the named labels. -/
theorem endpoints {n : ℕ} {x y : Pair S} (q : m.pairGraph.Walk x y n) :
    (m.run x.val.1 (LabelCounts.read m.pairGraph m.label q),
     m.run x.val.2 (LabelCounts.read m.pairGraph m.label q)) = y.val := by
  induction q with
  | nil => simp [Machine.run]
  | cons e q ih =>
    simpa [LabelCounts.read, Machine.run, List.ofFn_succ, Machine.pairGraph,
      Machine.label] using ih

/-- Spatial words, including the empty word. The walk reads right to left. -/
theorem finite_iff {n : ℕ} (w : Word A ⟨n⟩) :
    ¬ m.resets (reverseWord w) ↔
    ∃ x y, ∃ q : m.pairGraph.Walk x y n,
      LabelCounts.read m.pairGraph m.label q = reverseWord w := by
  refine ⟨survive m _, ?_⟩
  rintro ⟨x, y, q, hq⟩ h
  have he := endpoints m q
  rw [hq] at he
  apply y.property
  have a := congrArg Prod.fst he
  have b := congrArg Prod.snd he
  exact a.symm.trans ((h x.val.1 x.val.2).trans b)
end Finite

section Consistency
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] (m : Machine S A)

/-- The one-letter test supplies a real edge even before compactness. -/
theorem edge_at {z : Line A} (h : allBlocks m z) (a : ℤ) :
    ∃ e : m.Edge, m.label e = z a := by
  classical
  obtain ⟨x, y, q, hq⟩ := (finite_iff m (block z a 1)).mp (h a 1 (by decide))
  refine ⟨LabelCounts.read m.pairGraph id q 0, ?_⟩
  rw [← read_names m.pairGraph m.label q 0, hq]
  change z (a + ((0 : Fin 1).rev.val : ℤ)) = z a
  simp

/-- One assignment satisfies all overlaps. Scan time i reads site -i. -/
theorem consistent [DecidableEq S] {z : Line A} (h : allBlocks m z) :
    ∃ p : ℤ → m.Edge, ∀ i, m.label (p i) = z (-i) ∧
      m.pairGraph.dst (p i) = m.pairGraph.src (p (i+1)) := by
  obtain ⟨p, hp⟩ := presented_of_walks m.pairGraph m.label z
    (fun a n hn => (finite_iff m (block z a n)).mp (h a n hn))
  refine ⟨p.val, fun i => ⟨?_, p.property i⟩⟩
  simpa [spatial] using congrFun hp (-i)
end Consistency

section Depth
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
local notation "M" => (Iterate.scan f t ht)
local notation "Q" => (Iterate.Q f t ht)

section Graphs
variable [DecidableEq (f.Boundary t)]
  (D : Set (Pair (f.Boundary t))) [DecidablePred (· ∈ D)]
local notation "J" => (Graph.induced Q D)
local notation "outs" => (fun e => Machine.label M (Subtype.val e))

theorem forget_internal : presented J outs ⊆ presented Q (Machine.label M) := by
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨fun k => (p.val k).val, fun k => congrArg Subtype.val (p.property k)⟩, rfl⟩

/-- Inducing on every vertex retains both registers and every edge name. -/
theorem full_ambiguous : presented Q (Machine.label M) ⊆ AmbiguityUnion.ambiguous f t := by
  classical
  rintro _ ⟨p, rfl⟩
  have liftAll (W : Set (Pair (f.Boundary t))) [DecidablePred (· ∈ W)]
      (hw : ∀ v, v ∈ W) : spatial Q (Machine.label M) p ∈ AmbiguityUnion.ambiguous f t := by
    let q : BiPath (Graph.induced Q W) :=
      ⟨fun k => ⟨p.val k, hw _, hw _⟩, fun k => Subtype.ext (p.property k)⟩
    exact InternalAmbiguity.output_subset f t ht W ⟨q, rfl⟩
  exact liftAll Set.univ Set.mem_univ
end Graphs

theorem two_preimages {z : Line A} (h : allBlocks M z) :
    ∃ x y, x ≠ y ∧ f.lineAt t x = z ∧ f.lineAt t y = z := by
  classical
  exact full_ambiguous f t ht (reset_path f t ht h)
end Depth

section Shifts
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
local notation "M" => (Iterate.scan f t ht)
local notation "Q" => (Iterate.Q f t ht)

/-- Quantify over the language of an arbitrary family, including length zero. -/
def allWords (Z : Set (Line A)) : Prop :=
  ∀ n (w : Word A ⟨n⟩), (∃ z ∈ Z, ∃ a, block z a n = w) →
    ¬ Machine.resets M (reverseWord w)

section Graphs
variable [DecidableEq (f.Boundary t)]
  (D : Set (Pair (f.Boundary t))) [DecidablePred (· ∈ D)]
local notation "J" => (Graph.induced Q D)
local notation "outs" => (fun e => Machine.label M (Subtype.val e))

theorem path_nonreset {z : Line A} (h : z ∈ presented Q (Machine.label M))
    (a : ℤ) (n : ℕ) : ¬ Machine.resets M (reverseWord (block z a n)) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨x, y, q, hq⟩ := window Q p a n (A := A)
  apply (finite_iff M _).mpr
  refine ⟨x, y, q, ?_⟩
  rw [hq (Machine.label M), reverseWord_involutive _]

/-- No criticality or even strong connectivity is needed for this direction. -/
theorem internal_words : allWords f t ht (presented J outs) := by
  rintro n _ ⟨z, hz, a, rfl⟩
  exact path_nonreset f t ht (forget_internal f t ht D hz) a n

theorem component_words {Z : Set (Line A)} (h : Z ⊆ presented J outs) :
    allWords f t ht Z := by
  rintro n w ⟨z, hz, a, e⟩
  exact internal_words f t ht D n w ⟨z, h hz, a, e⟩
end Graphs

theorem words_ambiguous {Z : Set (Line A)} (h : allWords f t ht Z) :
    Z ⊆ AmbiguityUnion.ambiguous f t := by
  intro z hz
  exact two_preimages f t ht (fun a n _ => h n _ ⟨z, hz, a, rfl⟩)

theorem positive_words_iff (Z : Set (Line A)) :
    allWords f t ht Z ↔ ∀ z ∈ Z, allBlocks M z := by
  classical
  constructor
  · exact fun h z hz a n _ => h n _ ⟨z, hz, a, rfl⟩
  · rintro h n _ ⟨z, hz, a, rfl⟩
    exact path_nonreset f t ht (reset_path f t ht (h z hz)) a n
end Shifts
end P2A.ResetPath
