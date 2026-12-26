import P2A.TwoSidedLabels
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
Two-sided shifts from finite named-edge presentations. Scan time is the
negative of the spatial coordinate. Words in the spatial language are lists
in increasing spatial order, including the word of length zero.
-/
namespace P2A.SoficPresentation

open P2A.Core P2A.Walks P2A.TwoSidedLabels

universe u v w

variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (l : E → A)

/-- Translation by any integer in space. -/
def shift (d : ℤ) (x : Line A) : Line A := fun i => x (i + d)

/-- Each translate has exactly the same range, even for empty presentations. -/
theorem shift_image (d : ℤ) :
    shift d '' presented G l = presented G l := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact translate G l hy d
  · intro hx
    refine ⟨shift (-d) x, translate G l hx (-d), ?_⟩
    funext i
    simp [shift]

section Topology

/-- A closed constraint per scan step, intersected over all integer times. -/
theorem closed_paths [TopologicalSpace E] [DiscreteTopology E] :
    IsClosed {p : ℤ → E | ∀ k, G.dst (p k) = G.src (p (k + 1))} := by
  letI : TopologicalSpace V := ⊥
  letI : DiscreteTopology V := ⟨rfl⟩
  rw [Set.setOf_forall]
  refine isClosed_iInter fun k => isClosed_eq ?_ ?_
  · exact (continuous_of_discreteTopology (f := G.dst)).comp (continuous_apply k)
  · exact (continuous_of_discreteTopology (f := G.src)).comp (continuous_apply (k+1))

theorem compact_paths [TopologicalSpace E] [DiscreteTopology E] :
    CompactSpace (BiPath G) :=
  isCompact_iff_compactSpace.mp (closed_paths G).isCompact

/-- Coordinate i reads exactly the named edge at scan time -i. -/
theorem continuous_spatial [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace A] : Continuous (spatial G l) := by
  refine continuous_pi fun i => ?_
  exact (continuous_of_discreteTopology (f := l)).comp
    ((continuous_apply (-i)).comp continuous_subtype_val)

/-- Use the discrete topology internally on the finite edge type. -/
theorem compact_presented [TopologicalSpace A] : IsCompact (presented G l) := by
  letI : TopologicalSpace E := ⊥
  letI : DiscreteTopology E := ⟨rfl⟩
  letI : CompactSpace (BiPath G) := compact_paths G
  exact isCompact_range (continuous_spatial G l)

theorem closed_presented [TopologicalSpace A] [T2Space A] :
    IsClosed (presented G l) :=
  (compact_presented G l).isClosed

end Topology

/-- A word occurs at an arbitrary integer origin on a single line. -/
def Occurs (X : Set (Line A)) (wrd : List A) : Prop :=
  ∃ (n : ℕ) (z : Line A), z ∈ X ∧ ∃ a : ℤ, List.ofFn (block z a n) = wrd

/-- Every ordered pair of admissible words admits an admissible bridge. -/
def Irreducible (X : Set (Line A)) : Prop :=
  ∀ u v, Occurs X u → Occurs X v →
    ∃ b, Occurs X b ∧ Occurs X (u ++ b ++ v)

/-- The witness includes the finite vertex and named edge types.
The two universe levels allow presentations with separate edge and vertex types. -/
def FinitePresentation.{i,j,k} {B : Type k} (X : Set (Line B)) : Prop :=
  ∃ (W : Type i) (F : Type j) (iw : Fintype W) (ifn : Fintype F)
    (H : @Graph W F iw ifn) (readout : F → B),
    X = @presented W F B iw ifn H readout

/-- Subshifts here are nonempty. The topology is the product topology on lines. -/
structure IrreducibleSofic.{i,j,k} {B : Type k} [Fintype B]
    [TopologicalSpace B] [DiscreteTopology B] (X : Set (Line B)) : Prop where
  nonempty : X.Nonempty
  closed : IsClosed X
  invariant : ∀ d : ℤ, shift d '' X = X
  finite : FinitePresentation.{i,j,k} X
  irreducible : Irreducible X

theorem finite_presentation :
    FinitePresentation.{u,v,w} (presented G l) :=
  ⟨V, E, inferInstance, inferInstance, G, l, rfl⟩

/-- The finite block interface and spatial list convention agree exactly. -/
theorem occurs_iff_blocks (a : List A) :
    Occurs (presented G l) a ↔
      ∃ (n : ℕ) (b : Word A ⟨n⟩), b ∈ blocks G l n ∧ List.ofFn b = a := by
  constructor
  · rintro ⟨n, z, hz, i, rfl⟩
    exact ⟨n, block z i n, ⟨z, hz, i, rfl⟩, rfl⟩
  · rintro ⟨n, b, ⟨z, hz, i, rfl⟩, rfl⟩
    exact ⟨n, z, hz, i, rfl⟩

/-- Labels in spatial order along a finite scan walk. -/
def spelling {x y : V} {n : ℕ} (q : G.Walk x y n) : List A :=
  (List.ofFn (LabelCounts.read G l q)).reverse

theorem spelling_length {x y : V} {n : ℕ} (q : G.Walk x y n) :
    (spelling G l q).length = n := by
  simp [spelling]

/-- The second walk in scan time spells the first spatial word. -/
theorem splice {x y z : V} {n m : ℕ} (p : G.Walk x y n) (q : G.Walk y z m) :
    ∃ r : G.Walk x z (m+n), spelling G l r = spelling G l q ++ spelling G l p := by
  induction p with
  | nil => exact ⟨q, by simp [spelling]⟩
  | cons e p ih =>
    obtain ⟨r, hr⟩ := ih q
    refine ⟨.cons e r, ?_⟩
    simp only [spelling, LabelCounts.read, List.ofFn_cons,
      List.reverse_cons] at hr ⊢
    rw [hr, List.append_assoc]

section Component
variable [DecidableEq V] {D : Set V} [DecidablePred (· ∈ D)]
  (hD : G.cyclic D) (label : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} → A)
local notation "H" => (Graph.induced G D)
include hD

/-- All and only reversed internal walk spellings occur, including length zero. -/
theorem occurs_iff_walk (a : List A) :
    Occurs (presented H label) a ↔
      ∃ (n : ℕ) (x y : D) (q : (H).Walk x y n), spelling H label q = a := by
  classical
  rw [occurs_iff_blocks]
  constructor
  · rintro ⟨n, b, hb, rfl⟩
    rw [blocks_eq G hD label] at hb
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨⟨x, y, q⟩, rfl⟩ := (LabelCounts.mem_language H label w).mp hw
    exact ⟨n, x, y, q, (ofFn_reverseWord _).symm⟩
  · rintro ⟨n, x, y, q, rfl⟩
    obtain ⟨p, hp⟩ := walk_window G hD label q
    exact ⟨n, reverseWord (LabelCounts.read H label q),
      ⟨spatial H label p, ⟨p, rfl⟩, 1 - n, hp⟩, ofFn_reverseWord _⟩

/-- Join u to v in space by going from the end of v to the start of u
in scan order. The bridge may even be chosen nonempty. -/
theorem positive_bridge {u v : List A} (hu : Occurs (presented H label) u)
    (hv : Occurs (presented H label) v) :
    ∃ b : List A, 0 < b.length ∧ Occurs (presented H label) b ∧
      Occurs (presented H label) (u ++ b ++ v) := by
  obtain ⟨n, x, y, p, rfl⟩ := (occurs_iff_walk G hD label _).mp hu
  obtain ⟨m, s, t, q, rfl⟩ := (occurs_iff_walk G hD label _).mp hv
  obtain ⟨k, hk, hp⟩ := InternalWalks.cyclic_positive G hD t x
  obtain ⟨c⟩ := (InternalWalks.pow_pos_iff H t x k).mp hp
  obtain ⟨left, hl⟩ := splice H label c p
  obtain ⟨whole, hw⟩ := splice H label q left
  refine ⟨spelling H label c, ?_, (occurs_iff_walk G hD label _).mpr
    ⟨k, t, x, c, rfl⟩, (occurs_iff_walk G hD label _).mpr
    ⟨_, s, y, whole, ?_⟩⟩
  · rw [spelling_length]
    exact hk
  · rw [hw, hl]

theorem irreducible_presented : Irreducible (presented H label) := by
  intro u v hu hv
  obtain ⟨b, _, hb, hab⟩ := positive_bridge G hD label hu hv
  exact ⟨b, hb, hab⟩

theorem component [Fintype A] [TopologicalSpace A] [DiscreteTopology A] :
    IrreducibleSofic.{u,v,w} (presented H label) where
  nonempty := presented_nonempty G hD label
  closed := closed_presented H label
  invariant := shift_image H label
  finite := finite_presentation H label
  irreducible := irreducible_presented G hD label

end Component

section Pair

variable [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  (f : Rule A) (t : Depth) (ht : 0 < t.val) [DecidableEq (f.Boundary t)]
  (D : Set (Pair (f.Boundary t))) [DecidablePred (· ∈ D)]
local notation "J" => (Graph.induced (Iterate.Q f t ht) D)
local notation "ins" => (fun e => InputLabels.input f t ht (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f t ht) (Subtype.val e))

/-- Both readouts of the same cyclic component, for any positive depth. -/
theorem pair_labels (hD : (Iterate.Q f t ht).cyclic D) :
    IrreducibleSofic.{w,w,w} (presented J outs) ∧
    IrreducibleSofic.{w,w,w} (presented J ins) :=
  ⟨component (Iterate.Q f t ht) hD outs, component (Iterate.Q f t ht) hD ins⟩

end Pair

/-- The one-step output shift and first inserted-input shift. -/
theorem one_step_labels [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
    (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)]
    (hD : (Iterate.Q f ⟨1⟩ one_pos).cyclic D) :
    IrreducibleSofic.{w,w,w} (presented ((Iterate.Q f ⟨1⟩ one_pos).induced D)
      (fun e => (Iterate.scan f ⟨1⟩ one_pos).label e.val)) ∧
    IrreducibleSofic.{w,w,w} (presented ((Iterate.Q f ⟨1⟩ one_pos).induced D)
      (fun e => InputLabels.input f ⟨1⟩ one_pos e.val)) :=
  pair_labels f ⟨1⟩ one_pos D hD

end P2A.SoficPresentation
