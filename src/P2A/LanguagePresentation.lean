import P2A.TransitivePoint
import P2A.AmbiguityUnion

/-! Resolving presentations, avoidance of a finite word and fixed-depth images. -/
namespace P2A.LanguagePresentation
open P2A.Core P2A.SoficPresentation P2A.TwoSidedLabels P2A.TailLanguage
open P2A.BlockEntropyLimit P2A.CriticalLift P2A.Walks Filter
open scoped Classical Topology
attribute [local instance] P2A.Walks.walkEnum
universe u v w

variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (l : E → A)

/-- A single finite walk need not extend. Walks for every interval suffice. -/
theorem finite_test (z : Line A) :
    z ∈ presented G l ↔ ∀ (s : ℤ) (n : ℕ), ∃ x y, ∃ q : G.Walk x y n,
      ∀ i : Fin n, LabelCounts.read G l q i = z (-(s+i.val)) := by
  constructor
  · rintro ⟨p, rfl⟩ s n
    obtain ⟨q, hq⟩ := segment G p s n
    refine ⟨_, _, q, fun i => ?_⟩
    rw [read_names, hq]
    simp only [spatial, neg_neg]
  intro h
  letI : TopologicalSpace E := ⊥
  letI : DiscreteTopology E := ⟨rfl⟩
  let U : ℤ → Set (ℤ → E) := fun i =>
    {p | ¬ (l (p i) = z (-i) ∧ G.dst (p i) = G.src (p (i+1)))}
  have op (i : ℤ) : IsOpen (U i) := by
    let bad : Set (E × E) := {e | ¬ (l e.1 = z (-i) ∧ G.dst e.1 = G.src e.2)}
    have c : Continuous (fun p : ℤ → E => (p i, p (i+1))) :=
      (continuous_apply i).prodMk (continuous_apply (i+1))
    exact (isOpen_discrete bad).preimage c
  by_contra hn
  have cov : Set.univ ⊆ ⋃ i, U i := by
    intro p _
    by_contra miss
    have good (i : ℤ) : l (p i) = z (-i) ∧ G.dst (p i) = G.src (p (i+1)) :=
      Classical.byContradiction fun e => miss (Set.mem_iUnion.mpr ⟨i, e⟩)
    apply hn
    refine ⟨⟨p, fun i => (good i).2⟩, ?_⟩
    funext i
    change l (p (-i)) = z i
    simpa using (good (-i)).1
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U op cov
  let r := S.sup Int.natAbs
  let n := r + r + 2
  have hn' : 0 < n := by unfold n; omega
  obtain ⟨x, y, q, hq⟩ := h (-(r : ℤ)) n
  let e := LabelCounts.read G id q
  let p : ℤ → E := fun i =>
    if hi : (i+r).toNat < n then e ⟨_, hi⟩ else e ⟨0, hn'⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ p))
  obtain ⟨his, bad⟩ := Set.mem_iUnion.mp hi
  have b : i.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) his
  have h0 : (i+r).toNat < n := by unfold n; omega
  have h1 : (i+1+r).toNat < n := by unfold n; omega
  let j : Fin n := ⟨_, h0⟩
  let k : Fin n := ⟨_, h1⟩
  have a : p i = e j := dif_pos h0
  have c : p (i+1) = e k := dif_pos h1
  apply bad
  rw [a,c]
  refine ⟨?_, (chain G q).2.2 j k (by simp only [j,k]; omega)⟩
  change l (LabelCounts.read G id q j) = _
  rw [← read_names G l q j, hq]
  exact congrArg z (by simp only [j]; omega)

variable [Fintype A] [DecidableEq A]

/-- Nonempty vertex subsets with one edge per enabled label. -/
theorem determinize :
    ∃ (B : Type u) (F : Type (max u w)) (ib : Fintype B) (ie : Fintype F)
      (H : @Graph B F ib ie) (a : F → A),
      LabelCounts.RightResolving H a ∧ presented G l = presented H a := by
  let B := {s : Set V // s.Nonempty}
  let step : B → A → Set V := fun s a =>
    {y | ∃ e, G.src e ∈ s.val ∧ l e = a ∧ G.dst e = y}
  let F := {p : B × A // (step p.1 p.2).Nonempty}
  let H : Graph B F := ⟨fun e => e.val.1, fun e => ⟨_, e.property⟩⟩
  let a : F → A := fun e => e.val.2
  refine ⟨B, F, inferInstance, inferInstance, H, a, ?_, ?_⟩
  · exact fun _ _ hs ha => Subtype.ext (Prod.ext hs ha)
  have forward {x y : V} {n : ℕ} (q : G.Walk x y n) (s : B) (hx : x ∈ s.val) :
      ∃ t, ∃ p : H.Walk s t n, LabelCounts.read H a p = LabelCounts.read G l q := by
    induction q generalizing s with
    | nil => exact ⟨s, .nil _, rfl⟩
    | cons e q ih =>
      have h : G.dst e ∈ step s (l e) := ⟨e, hx, rfl, rfl⟩
      let d : F := ⟨(s, l e), G.dst e, h⟩
      obtain ⟨t, p, hp⟩ := ih (H.dst d) h
      refine ⟨t, .cons d p, ?_⟩
      rw [LabelCounts.read, LabelCounts.read, hp]
  have back {s t : B} {n : ℕ} (p : H.Walk s t n) (y : V) (hy : y ∈ t.val) :
      ∃ x ∈ s.val, ∃ q : G.Walk x y n, LabelCounts.read G l q = LabelCounts.read H a p := by
    induction p with
    | nil => exact ⟨y, hy, .nil _, rfl⟩
    | cons d p ih =>
      obtain ⟨z, hz, q, hq⟩ := ih hy
      change z ∈ step (H.src d) (a d) at hz
      obtain ⟨e, he, hl, rfl⟩ := hz
      refine ⟨_, he, .cons e q, ?_⟩
      rw [LabelCounts.read, LabelCounts.read, hl, hq]
  ext z
  rw [finite_test G l, finite_test H a]
  constructor
  · intro h s n
    obtain ⟨x, y, q, hq⟩ := h s n
    obtain ⟨t, p, hp⟩ := forward q ⟨{x}, x, rfl⟩ rfl
    exact ⟨_, t, p, fun i => (congrFun hp i).trans (hq i)⟩
  · intro h s n
    obtain ⟨u, t, p, hp⟩ := h s n
    obtain ⟨y, hy⟩ := t.property
    obtain ⟨x, _, q, hq⟩ := back p y hy
    exact ⟨x, y, q, fun i => (congrFun hq i).trans (hp i)⟩

variable [TopologicalSpace A] [DiscreteTopology A]

/-- Towards spatial infinity, scan times decrease. A coinitial vertex
determines one component containing all sufficiently negative edges. -/
theorem recurrent {z : Line A} (hz : RightTransitive (presented G l) z) :
    ∃ D, G.cyclic D ∧ presented G l =
      presented (G.induced D) (fun e => l e.val) := by
  obtain ⟨⟨p, rfl⟩, hr⟩ := hz
  let v : ℤ → V := fun i => G.src (p.val i)
  have reach {i j : ℤ} (h : i ≤ j) : G.reach (v i) (v j) := by
    obtain ⟨q, _⟩ := segment G p i (j-i).toNat
    rw [show i + ((j-i).toNat : ℤ) = j by omega] at q
    exact ⟨_, ⟨q⟩⟩
  have rep : ∃ x, ∀ b : ℤ, ∃ i ≤ b, v i = x := by
    by_contra! h
    choose bound hb using h
    obtain ⟨m, hm⟩ := (Set.finite_range bound).bddBelow
    exact hb (v m) m (hm (Set.mem_range_self (v m))) rfl
  obtain ⟨x, hx⟩ := rep
  obtain ⟨k, _, hk⟩ := hx 0
  let D := G.component x
  have inside (i : ℤ) (hi : i ≤ k) : v i ∈ D := by
    obtain ⟨j, hj, ej⟩ := hx i
    exact ⟨ej ▸ reach hj, hk ▸ reach hi⟩
  have dst (i : ℤ) (hi : i < k) : G.dst (p.val i) ∈ D := by
    rw [p.property i]
    exact inside _ (by omega)
  have hd : G.cyclic D := InternalWalks.cyclic_of_walk G (S := D) ⟨x, rfl⟩
    (inside (k-1) (by omega)) (dst (k-1) (by omega)) one_pos
    (.cons (p.val (k-1)) (.nil _))
  let H := G.induced D
  let a := fun e : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} => l e.val
  obtain ⟨q, _, hq, _, _⟩ := TwoSidedLabels.extend G hd
    (Graph.Walk.nil (G := H) (⟨v k, inside k le_rfl⟩ : D))
  let r : ℤ → {e : E // G.src e ∈ D ∧ G.dst e ∈ D} := fun i =>
    if h : i < k then ⟨p.val i, inside i h.le, dst i h⟩ else q.val (i-k)
  have link (i : ℤ) : H.dst (r i) = H.src (r (i+1)) := by
    by_cases h : i < k
    · by_cases h' : i+1 < k
      · simp only [r, dif_pos h, dif_pos h']
        exact Subtype.ext (p.property i)
      · have e : i+1 = k := by omega
        rw [e]
        simp only [r, dif_pos h, dif_neg (lt_irrefl k), sub_self]
        refine Eq.trans ?_ hq.symm
        exact Subtype.ext ((p.property i).trans (congrArg v e))
    · have h' : ¬ i+1 < k := by omega
      simp only [r, dif_neg h, dif_neg h']
      rw [show i+1-k = i-k+1 by omega]
      exact q.property _
  let u : BiPath H := ⟨r, link⟩
  have tail : Tail (presented H a) (spatial G l p) (1-k) := by
    intro b hb n
    refine ⟨spatial H a u, ⟨u, rfl⟩, b, ?_⟩
    funext i
    have h : -(b+(i.val : ℤ)) < k := by omega
    change l (r (-(b+(i.val : ℤ)))).val = l (p.val _)
    simp only [r, dif_pos h]
  refine ⟨D, hd, Set.Subset.antisymm
    (subset_of_tail (closed_presented H a) (shift_image H a) hr tail) ?_⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨fun i => (w.val i).val, fun i => congrArg Subtype.val (w.property i)⟩, rfl⟩

variable {Z : Set (Line A)}

/-- Construct a cyclic resolving presentation from the supplied graph.
The alphabet and original vertex universes bound the new edge universe. -/
theorem resolution (hs : IrreducibleSofic.{u,v,w} Z) :
    ∃ (B : Type u) (F : Type (max u w)) (ib : Fintype B) (ie : Fintype F)
      (H : @Graph B F ib ie) (a : F → A),
      H.cyclic Set.univ ∧ Z = presented H a ∧ LabelCounts.RightResolving H a ∧
      LabelCounts.BoundedBy H a (Fintype.card B) := by
  obtain ⟨V, E, iv, ie, G, l, eq⟩ := hs.finite
  letI : Fintype V := iv
  letI : Fintype E := ie
  obtain ⟨B, F, ib, iF, H, a, det, he⟩ := determinize G l
  letI : Fintype B := ib
  letI : Fintype F := iF
  obtain ⟨z, hz⟩ := (TransitivePoint.sofic hs).1
  rw [eq, he] at hz
  obtain ⟨D, hd, e⟩ := recurrent H a hz
  have rr := LabelCounts.induced_resolving H a det D
  letI : DecidableEq D := fun x y => Classical.propDecidable (x = y)
  exact ⟨D, _, inferInstance, inferInstance, H.induced D, fun e => a e.val,
    ComponentPerron.internal_cyclic H hd, eq.trans (he.trans e), rr,
    LabelCounts.bounded_by_starts _ _ rr⟩

section Words
variable [DecidableEq V]

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] in
/-- Close a walk by a positive return. This includes an empty prefix. -/
theorem spatial_words (hg : G.cyclic Set.univ) (n : ℕ) :
    blocks G l n = ↑((LabelCounts.language G l n).image reverseWord) := by
  ext w
  rw [Finset.mem_coe, Finset.mem_image]
  constructor
  · intro hw
    exact ⟨_, MissingWord.scan_mem G l hw, reverseWord_involutive w⟩
  rintro ⟨a, ha, rfl⟩
  obtain ⟨⟨x, y, q⟩, rfl⟩ := (LabelCounts.mem_language G l a).mp ha
  obtain ⟨m, hm, h⟩ := InternalWalks.cyclic_positive G hg
    ⟨y, Set.mem_univ _⟩ ⟨x, Set.mem_univ _⟩
  rw [InternalWalks.scc_pow G hg.1] at h
  obtain ⟨r⟩ := (InternalWalks.pow_pos_iff G y x m).mp h
  obtain ⟨c, _, hc⟩ := close_prefix G q r hm
  have hp : 0 < m+n := by omega
  let p := periodic G c hp
  refine ⟨spatial G l p, ⟨p, rfl⟩, 1 - n, ?_⟩
  funext i
  change l (p.val (-(1 - (n : ℤ) + i.val))) = LabelCounts.read G l q i.rev
  have hi : i.val < n := i.isLt
  have hr : i.rev.val = n - (i.val + 1) := rfl
  rw [show -(1 - (n : ℤ) + i.val) = (i.rev.val : ℤ) by omega]
  change l (LabelCounts.read G id c (TwoSidedLabels.phase hp i.rev.val)) = _
  rw [phase_nat hp _ (by omega), hc, read_names G l q]

theorem radius_formula (hg : G.cyclic Set.univ) {K : ℕ}
    (hb : LabelCounts.BoundedBy G l K) :
    1 ≤ rho G ∧ entropy (presented G l) = Real.log (rho G) ∧
    ∀ n, RecodedEntropy.count (presented G l) n = LabelCounts.count G l n := by
  have counts (n : ℕ) : RecodedEntropy.count (presented G l) n = LabelCounts.count G l n := by
    rw [RecodedEntropy.count, ComponentEntropy.language_eq, spatial_words G l hg]
    change Nat.card ↥((LabelCounts.language G l n).image reverseWord) = _
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact LabelCounts.spatial_count G l n
  have root : Tendsto (fun n : ℕ =>
      (RecodedEntropy.count (presented G l) n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (rho G)) := by
    have cap : LabelCounts.BoundedBy G l (K+1) :=
      fun n a => (hb n a).trans (Nat.le_succ K)
    apply (LabelCounts.count_root G l (Nat.succ_pos K) cap).congr'
    filter_upwards with n
    rw [counts]
  have ne := (LabelsClosure.full_sofic G l hg).nonempty
  obtain ⟨low, lim⟩ := ComponentEntropy.rate_of_root ne root
  exact ⟨low, tendsto_nhds_unique (ProperEntropy.rate_limit ne) lim, counts⟩
end Words

/-- Finite spatial blocks. Empty left and right remainders are permitted
in IsInfix, so occurrences touching either boundary are excluded too. -/
def avoiders (Z : Set (Line A)) {m : ℕ} (u : Word A ⟨m⟩) (n : ℕ) :
    Set (Word A ⟨n⟩) :=
  {b | b ∈ Collar.language n Z ∧ ¬ List.IsInfix (List.ofFn u) (List.ofFn b)}

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem finite_avoidance [DecidableEq V] (hg : G.cyclic Set.univ)
    {m : ℕ} (u : Word A ⟨m⟩) (hm : 0 < m) (hu : u ∈ Collar.language m (presented G l)) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < rho G ∧ ∀ n : ℕ,
      (Nat.card (avoiders (presented G l) u n) : ℝ) ≤ C * θ ^ n := by
  obtain ⟨a, _⟩ := hg.2
  letI : Nonempty V := ⟨a⟩
  have reach (x y : V) : ∃ n : ℕ, 0 < n ∧ 0 < (G.adj ^ n) x y := by
    obtain ⟨n, hn, hxy⟩ := InternalWalks.cyclic_positive G hg
      ⟨x, Set.mem_univ _⟩ ⟨y, Set.mem_univ _⟩
    rw [InternalWalks.scc_pow G hg.1] at hxy
    exact ⟨n, hn, hxy⟩
  obtain ⟨_, hr, p, _, hpos, _, he, _⟩ := Positive.positive_eigenvectors G.adj reach
  rw [ComponentEntropy.language_eq] at hu
  obtain ⟨C, θ, hC, hθ, lt, rate⟩ := AvoidanceRate.avoiding_names G l hg
    (reverseWord u) hm (MissingWord.scan_mem G l hu) hr hpos he
  refine ⟨C, θ, hC, hθ, lt, fun n => ?_⟩
  have map (b : ↥(avoiders (presented G l) u n)) :
      reverseWord b.val ∈ MissingWord.avoiding G l (reverseWord u) n := by
    refine (MissingWord.mem_avoiding G l).mpr ⟨MissingWord.scan_mem G l b.property.1, ?_⟩
    rintro ⟨s, t, e⟩
    apply b.property.2
    refine ⟨t.reverse, s.reverse, ?_⟩
    simpa only [ofFn_reverseWord, List.reverse_append, List.reverse_reverse,
      List.append_assoc] using congrArg List.reverse e
  have bound : Nat.card (avoiders (presented G l) u n) ≤
      (MissingWord.avoiding G l (reverseWord u) n).card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun b : ↥(avoiders (presented G l) u n) =>
      (⟨reverseWord b.val, map b⟩ : ↥(MissingWord.avoiding G l (reverseWord u) n)))
    intro b c e
    exact Subtype.ext (reverseWord_involutive.injective (congrArg Subtype.val e))
  exact (Nat.cast_le.mpr bound).trans (rate n)

theorem avoidance (hs : IrreducibleSofic.{u,v,w} Z) {m : ℕ} (u : Word A ⟨m⟩)
    (hm : 0 < m) (hu : u ∈ Collar.language m Z) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < Real.exp (entropy Z) ∧ ∀ n : ℕ,
      (Nat.card (avoiders Z u n) : ℝ) ≤ C * θ ^ n := by
  obtain ⟨B, F, ib, ie, H, a, hg, eq, _, hb⟩ := resolution hs
  letI : Fintype B := ib
  letI : Fintype F := ie
  rw [eq] at hu ⊢
  obtain ⟨low, ent, _⟩ := radius_formula H a hg hb
  rw [ent, Real.exp_log (zero_lt_one.trans_le low)]
  exact finite_avoidance H a hg u hm hu

variable (f : Rule A) (j : ℕ)

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
/-- Choose a single interval separating all pairs in a finite sample. -/
theorem sample_bound (y : Line A) {N : ℕ}
    (e : Fin N ↪ {x : Line A // f.lineAt ⟨j⟩ x = y}) :
    N ≤ Fintype.card A ^ (j * f.span) := by
  have sep (p : Fin N × Fin N) :
      ∃ i : ℤ, (e p.1).val i = (e p.2).val i → p.1 = p.2 := by
    by_contra! h
    have he : p.1 = p.2 := e.injective (Subtype.ext (funext fun i => (h i).1))
    exact (h 0).2 he
  choose site hs using sep
  let r := Finset.univ.sup (fun p => (site p).natAbs)
  let n := r + r + 1
  let a := -(r : ℤ)
  let word := fun p : Fin N => Collar.readBlock (n + j*f.span) (e p).val a
  have fixed (p : Fin N) : Collar.recode f j n (word p) = Collar.readBlock n y a := by
    unfold word
    rw [Collar.recode_readBlock, (e p).property]
  have inj : Function.Injective (fun p => Collar.suffix n (j*f.span) (word p)) := by
    intro b c h
    have eq := Collar.recover f j n ((fixed b).trans (fixed c).symm) h
    have bd : (site (b,c)).natAbs ≤ r :=
      Finset.le_sup (f := fun p => (site p).natAbs) (Finset.mem_univ (b,c))
    let i : Fin (n + j*f.span) := ⟨(site (b,c) + r).toNat, by unfold n; omega⟩
    have ix : a + (i.val : ℤ) = site (b,c) := by simp only [a, i]; omega
    have hh := congrFun eq i
    change (e b).val (a + (i.val : ℤ)) = (e c).val (a + (i.val : ℤ)) at hh
    rw [ix] at hh
    exact hs (b,c) hh
  have h := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_fin, Fintype.card_pi_const] at h

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
theorem fibres (y : Line A) :
    Finite {x : Line A // f.lineAt ⟨j⟩ x = y} ∧
    Nat.card {x : Line A // f.lineAt ⟨j⟩ x = y} ≤ Fintype.card A ^ (j*f.span) := by
  let S := {x : Line A // f.lineAt ⟨j⟩ x = y}
  have fin : Finite S := by
    by_contra h
    letI : Infinite S := ⟨h⟩
    let m := Fintype.card A ^ (j*f.span)
    let inc : Fin (m+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    let emb := inc.trans (Infinite.natEmbedding S)
    exact Nat.not_succ_le_self m (sample_bound f j y emb)
  letI : Fintype S := Fintype.ofFinite S
  refine ⟨fin, ?_⟩
  change Nat.card S ≤ _
  rw [Nat.card_eq_fintype_card]
  exact sample_bound f j y (Fintype.equivFin S).symm.toEmbedding

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
theorem onto : Function.Surjective (f.lineAt ⟨j⟩) :=
  (AmbiguityUnion.onto f).iterate j

omit [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
theorem preserve (hne : Z.Nonempty) :
    entropy (f.lineAt ⟨j⟩ '' Z) = entropy Z ∧
    ∀ n, RecodedEntropy.count (f.lineAt ⟨j⟩ '' Z) n ≤
      RecodedEntropy.count Z (n+j*f.span) ∧
    RecodedEntropy.count Z (n+j*f.span) ≤
      RecodedEntropy.count (f.lineAt ⟨j⟩ '' Z) n * Fintype.card A ^ (j*f.span) := by
  refine ⟨?_, RecodedEntropy.count_bounds f j Z⟩
  exact tendsto_nhds_unique (ProperEntropy.rate_limit (hne.image _))
    (RecodedEntropy.image_entropy f j hne (ProperEntropy.rate_limit hne))

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- The literal higher-block graph is cyclic on its entire vertex set.
The bound on its path multiplicity also covers zero-width windows. -/
theorem windows [DecidableEq V] (hg : G.cyclic Set.univ)
    {K : ℕ} (hb : LabelCounts.BoundedBy G l K) :
    Graph.cyclic (WindowGraph.graph G (j*f.span)) Set.univ ∧
    presented (WindowGraph.graph G (j*f.span)) (RecodedPresentation.label G l f j) =
      f.lineAt ⟨j⟩ '' presented G l ∧
    LabelCounts.BoundedBy (WindowGraph.graph G (j*f.span)) (RecodedPresentation.label G l f j)
      (K * Fintype.card A ^ (j*f.span)) :=
  ⟨WindowCyclic.window_cyclic G _ hg, RecodedPresentation.presented_eq G l f j,
    RecodedMultiplicity.bounded G l f j hb⟩

theorem image_sofic (hs : IrreducibleSofic.{u,v,w} Z) :
    IrreducibleSofic.{max u w,max u w,w} (f.lineAt ⟨j⟩ '' Z) := by
  obtain ⟨B, F, ib, ie, H, a, hg, eq, _, hb⟩ := resolution hs
  letI : Fintype B := ib
  letI : Fintype F := ie
  obtain ⟨hw, ew, _⟩ := windows H a f j hg hb
  rw [eq, ← ew]
  exact LabelsClosure.full_sofic _ _ hw

end P2A.LanguagePresentation
