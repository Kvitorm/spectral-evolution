import P2A.SpatialDetection
import P2A.ResetPath
import P2A.TransitivePoint
import P2A.RingGrowth

/-! Both labels of the actual depth-t pair graph, spatial detection and reset. -/
namespace P2A.DepthRigidity
open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.TailLanguage
open P2A.BlockEntropyLimit P2A.CriticalLift P2A.SpatialDetection
open P2A.LabelsClosure Filter
open scoped Classical Topology
attribute [local instance] P2A.Walks.walkEnum
universe u v w

variable {A : Type w} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  (f : Rule A) (t : Depth) (ht : 0 < t.val)
local notation "Q" => (Iterate.Q f t ht)
local notation "Q₁" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "U" => (inShift f t ht)
local notation "Y" => (outShift f t ht)
local notation "M" => (AmbiguityUnion.ambiguous f t)

section Component
variable (D : Set (Pair (f.Boundary t)))
local notation "H" => (Graph.induced Q D)
local notation "ins" => (fun e => InputLabels.input f t ht (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f t ht) (Subtype.val e))

/-- Both readouts use the identical named edges. The multiplicity cap
is the number of possible starting vertices, including for length zero. -/
theorem presentation (hd : Graph.cyclic Q D) :
    IrreducibleSofic.{w,w,w} (U D) ∧ IrreducibleSofic.{w,w,w} (Y D) ∧
    f.lineAt t '' (U D) = Y D ∧
    LabelCounts.BoundedBy H ins (Fintype.card D) ∧
    LabelCounts.BoundedBy H outs (Fintype.card D) := by
  obtain ⟨sy, su⟩ := pair_labels f t ht D hd
  exact ⟨su, sy, image_eq f t ht D, InputLabels.internal_input_bound f t ht D,
    LabelCounts.internal_output_bound (Iterate.scan f t ht) D⟩
end Component

/-- Compare spatial block counts with path counts inside a cyclic class.
Bounded multiplicity supplies the ambient rate. The strict estimate for
a proper subshift needs no multiplicity bound on that subshift. -/
theorem label_minimal {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) {S : Set V} (hs : G.cyclic S)
    (l : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} → A)
    (hb : LabelCounts.BoundedBy (G.induced S) l (Fintype.card S)) :
    1 ≤ inside G S ∧ EntropyMinimalAt (presented (G.induced S) l) (inside G S) := by
  rw [inside_induced]
  letI : Nonempty S := (InternalWalks.cyclic_inputs G hs).1
  have root : Tendsto (fun n : ℕ =>
      (RecodedEntropy.count (presented (G.induced S) l) n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (rho (G.induced S))) := by
    apply (LabelCounts.count_root (G.induced S) l Fintype.card_pos hb).congr'
    filter_upwards with n
    rw [ComponentEntropy.component_count G hs l n]
  have ne := presented_nonempty G hs l
  obtain ⟨low, lim⟩ := ComponentEntropy.rate_of_root ne root
  have eq := tendsto_nhds_unique (ProperEntropy.rate_limit ne) lim
  refine ⟨low, eq, lim, ?_⟩
  intro X hn hc hi hp
  obtain ⟨hlt, hlim⟩ := RecodedDrop.cyclic_bound (G.induced S) l
    (ComponentPerron.internal_cyclic G hs) hn hc hi hp
  exact ⟨hlt, hlt.trans_eq eq.symm, hlim⟩

/-- Strict entropy drop for every nonempty proper closed invariant
subshift of either readout, with the common internal radius. -/
theorem minimal (D : Set (Pair (f.Boundary t))) (hd : Graph.cyclic Q D) :
    1 ≤ inside Q D ∧ EntropyMinimalAt (U D) (inside Q D) ∧
      EntropyMinimalAt (Y D) (inside Q D) := by
  obtain ⟨_, _, _, bi, bo⟩ := presentation f t ht D hd
  obtain ⟨low, mi⟩ := label_minimal Q hd _ bi
  exact ⟨low, mi, (label_minimal Q hd _ bo).2⟩

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- The radius used in the entropy floor is the one-step radius. -/
theorem common_radius : rho Q = rho Q₁ :=
  RingGrowth.rho_eq_one f t ht

variable {Z T : Set (Line A)} {x : Line A} {b : ℤ}

/-- Either label may witness the tail. Only the component shift is
used as a closed target for the recurrence argument. -/
theorem tail_rigid {D : Set (Pair (f.Boundary t))} (hd : Graph.cyclic Q D)
    (tag : T = U D ∨ T = Y D) (hx : RightTransitive Z x) (htail : Tail T x b)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    Critical Q D ∧ Z = T := by
  obtain ⟨lo, mu, my⟩ := minimal f t ht D hd
  obtain ⟨su, sy, _⟩ := presentation f t ht D hd
  have info : IrreducibleSofic.{w,w,w} T ∧ EntropyMinimalAt T (inside Q D) := by
    rcases tag with rfl | rfl
    · exact ⟨su, mu⟩
    · exact ⟨sy, my⟩
  have sub := subset_of_tail info.1.closed info.1.invariant hx.2 htail
  have pos : 0 < inside Q D := zero_lt_one.trans_le lo
  have ub : inside Q D ≤ rho Q := inside_le hd.1
  have hp' : 0 < rho Q := (common_radius f t ht).symm ▸ hp
  have hz' : Real.log (rho Q) ≤ entropy Z := by rwa [common_radius f t ht]
  have cmp : entropy T ≤ entropy Z := by
    rw [info.2.1]
    exact (Real.log_le_log pos ub).trans hz'
  have eq := info.2.rigid ⟨x, hx.1⟩ hc hi sub cmp
  rw [eq, info.2.1] at hz'
  exact ⟨⟨hd.1, hp', le_antisymm ub ((Real.log_le_log_iff hp' pos).mp hz')⟩, eq⟩

theorem output_detect (hx : RightTransitive Z x)
    (ha : x ∈ M) (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    ∃ D, Critical Q D ∧ Z = Y D := by
  obtain ⟨D, _, hd, htail, _⟩ := detect_output f t ht hx ha
  exact ⟨D, tail_rigid f t ht hd (Or.inr rfl) hx htail hc hi hp hz⟩

theorem input_detect (hx : RightTransitive Z x)
    (ha : f.lineAt t x ∈ M) (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    ∃ D, Critical Q D ∧ Z = U D := by
  obtain ⟨D, _, hd, htail, _⟩ := detect_input f t ht hx ha
  exact ⟨D, tail_rigid f t ht hd (Or.inl rfl) hx htail hc hi hp hz⟩

/-- Membership, ambiguity of all points, ambiguity of the supplied
transitive point, and existence of a transitive witness. -/
theorem output_criterion (hx : RightTransitive Z x)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    ((∃ D, Critical Q D ∧ Z = Y D) ↔ Z ⊆ M) ∧
    (Z ⊆ M ↔ x ∈ M) ∧
    (x ∈ M ↔ ∃ y, RightTransitive Z y ∧ y ∈ M) := by
  have allPts : (∃ D, Critical Q D ∧ Z = Y D) → Z ⊆ M := by
    rintro ⟨D, _, rfl⟩
    exact (converses f t ht D).1
  have extend : ∀ {y}, RightTransitive Z y → y ∈ M → Z ⊆ M :=
    fun hy ha => allPts (output_detect f t ht hy ha hc hi hp hz)
  refine ⟨⟨allPts, fun h => output_detect f t ht hx (h hx.1) hc hi hp hz⟩,
    ⟨fun h => h hx.1, extend hx⟩, ⟨fun h => ⟨x, hx, h⟩, ?_⟩⟩
  rintro ⟨y, hy, ha⟩
  exact extend hy ha hx.1

/-- On the input side the pointwise statement gives a distinct partner
for each specified input. That partner need not belong to Z. -/
theorem input_criterion (hx : RightTransitive Z x)
    (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    ((∃ D, Critical Q D ∧ Z = U D) ↔ Z ⊆ f.lineAt t ⁻¹' M) ∧
    (Z ⊆ f.lineAt t ⁻¹' M ↔ ∃ y, x ≠ y ∧ f.lineAt t x = f.lineAt t y) ∧
    (f.lineAt t x ∈ M ↔ ∃ y, RightTransitive Z y ∧ f.lineAt t y ∈ M) := by
  have allPts : (∃ D, Critical Q D ∧ Z = U D) → Z ⊆ f.lineAt t ⁻¹' M := by
    rintro ⟨D, _, rfl⟩
    exact (converses f t ht D).2
  have extend : ∀ {y}, RightTransitive Z y → f.lineAt t y ∈ M → Z ⊆ f.lineAt t ⁻¹' M :=
    fun hy ha => allPts (input_detect f t ht hy ha hc hi hp hz)
  refine ⟨⟨allPts, fun h => input_detect f t ht hx (h hx.1) hc hi hp hz⟩,
    ⟨fun h => (partner_iff f t).mp (h hx.1), fun h => extend hx ((partner_iff f t).mpr h)⟩,
    ⟨fun h => ⟨x, hx, h⟩, ?_⟩⟩
  rintro ⟨y, hy, ha⟩
  exact extend hy ha hx.1

/-- Reset. Words are in increasing spatial order and the reset test
consumes their reversals. The all-words formulation includes length zero. -/
theorem reset_equivalence (hs : IrreducibleSofic.{u,v,w} Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    ((∃ D, Critical Q D ∧ Z = Y D) ↔ ResetPath.allWords f t ht Z) ∧
    (ResetPath.allWords f t ht Z ↔ Z ⊆ M) ∧
    (Z ⊆ M ↔ ∃ D, Critical Q D ∧ Z = Y D) := by
  obtain ⟨z, htrans⟩ := (TransitivePoint.sofic hs).1
  have det := (output_criterion f t ht htrans hs.closed hs.invariant hp hz).1
  have restrict : (∃ D, Critical Q D ∧ Z = Y D) → ResetPath.allWords f t ht Z := by
    rintro ⟨D, _, rfl⟩
    exact ResetPath.internal_words f t ht D
  have mult : ResetPath.allWords f t ht Z → Z ⊆ M := ResetPath.words_ambiguous f t ht
  exact ⟨⟨restrict, fun h => det.mpr (mult h)⟩,
    ⟨mult, fun h => restrict (det.mpr h)⟩, det.symm⟩

/-- Testing only positive windows gives the same shift criterion. -/
theorem positive_test (hs : IrreducibleSofic.{u,v,w} Z)
    (hp : 0 < rho Q₁) (hz : Real.log (rho Q₁) ≤ entropy Z) :
    (∃ D, Critical Q D ∧ Z = Y D) ↔ ∀ z ∈ Z, ResetPath.allBlocks (Iterate.scan f t ht) z :=
  (reset_equivalence f t ht hs hp hz).1.trans (ResetPath.positive_words_iff f t ht Z)

end P2A.DepthRigidity
