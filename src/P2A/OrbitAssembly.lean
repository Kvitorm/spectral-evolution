import P2A.CriticalUnion
import P2A.LanguageDecision
import P2A.AvoidanceUpper

open P2A.Core P2A.CriticalLift P2A.TwoSidedLabels
open P2A.CriticalImage (outputs inputs)
open P2A.OrbitCancellation (forward)
open P2A.AvoidanceUpper (Avoid)
open P2A.CriticalUnion (family)
open P2A.LanguageDecision (generationTest)
open Filter Asymptotics
open scoped Classical

universe u

namespace P2A.OrbitAssembly

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) {t : ℕ}
local notation "Q₁" => (Iterate.Q f ⟨1⟩ Nat.zero_lt_one)
local notation "Y₁" => (outputs f)
local notation "U₁" => (inputs f)

/-- Only distinct output shifts, irrespective of the number of witnesses. -/
theorem seeds_finite : (Y₁).Finite := by
  let present := SpatialDetection.outShift f ⟨1⟩ Nat.zero_lt_one
  apply (Set.finite_range present).subset
  rintro X ⟨D,_,rfl⟩
  exact ⟨D,rfl⟩

theorem hit (pos : 0 < rho Q₁) (a : ℕ) {X : Set (Line A)} (hx : X ∈ Y₁) :
    f.onLine '' forward f a X ∈ Y₁ ↔ forward f a X ∈ U₁ := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨sofic,minimal⟩ := CriticalUnion.forward_properties f hx a
  exact CriticalImage.image_iff f pos sofic minimal.1

theorem merge (pos : 0 < rho Q₁) (a b : ℕ) {X Z : Set (Line A)}
    (hx : X ∈ Y₁) (hz : Z ∈ Y₁) (ne : forward f a X ≠ forward f b Z)
    (eq : f.onLine '' forward f a X = f.onLine '' forward f b Z) :
    forward f a X ∈ U₁ ∧ forward f b Z ∈ U₁ := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨sx,mx⟩ := CriticalUnion.forward_properties f hx a
  obtain ⟨sz,mz⟩ := CriticalUnion.forward_properties f hz b
  exact CriticalImage.both f pos sx sz mx.1 mz.1 ne eq

def NoReturn (t : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a < t → ∀ X ∈ Y₁, forward f a X ∉ Y₁

/-- Disjointness is at the level of whole shifts. -/
def Separate (t : ℕ) : Prop :=
  (Pairwise fun a b : Fin t => Disjoint (forward f a.val '' Y₁) (forward f b.val '' Y₁)) ∧
  ∀ a : Fin t, (forward f a.val '' Y₁).ncard = (Y₁).ncard

theorem criteria (t : ℕ) (pos : 0 < rho Q₁) :
    ((∀ a : ℕ, a + 1 < t → ∀ X ∈ Y₁, forward f a X ∉ U₁) ↔ NoReturn f t) ∧
    (Function.Injective (fun p : Fin t × Y₁ => forward f p.1.val p.2.val) ↔ NoReturn f t) ∧
    (Separate f t ↔ NoReturn f t) ∧
    (⋃ a : Fin t, forward f a.val '' Y₁).ncard ≤ t * (Y₁).ncard ∧
    ((⋃ a : Fin t, forward f a.val '' Y₁).ncard = t * (Y₁).ncard ↔ NoReturn f t) :=
  OrbitCancellation.line_criteria f Y₁ U₁ t (seeds_finite f)
    (fun a _ _ hx => hit f pos a hx)
    (fun a b _ _ _ hx _ hz => merge f pos a b hx hz)

/-- Compare the component-indexed test with membership of families of shifts. -/
theorem avoid_family (t : ℕ) :
    Avoid f t ↔ ∀ j : ℕ, j + 1 < t → ∀ X ∈ Y₁, forward f j X ∉ U₁ := by
  constructor
  · rintro h j hj X ⟨D,hD,rfl⟩ ⟨E,hE,e⟩
    exact h j hj D E hD hE e
  · intro h j hj D E hD hE e
    exact h j hj _ ⟨D,hD,rfl⟩ ⟨E,hE,e⟩

theorem avoid_iff (t : ℕ) (pos : 0 < rho Q₁) :
    (Avoid f t ↔ NoReturn f t) ∧ (Avoid f t ↔ Separate f t) := by
  have c := criteria f t pos
  have nr := (avoid_family f t).trans c.1
  exact ⟨nr, nr.trans c.2.2.1.symm⟩

theorem cancel (pos : 0 < rho Q₁) (h : Avoid f t)
    (a b : Fin t) (X Z : Y₁) (eq : forward f a.val X.val = forward f b.val Z.val) :
    a = b ∧ X = Z := by
  have inj := (criteria f t pos).2.1.mpr ((avoid_iff f t pos).1.mp h)
  have e : (a,X) = (b,Z) := inj eq
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- Change only the index type of the generation union. -/
theorem generation_union (ht : 0 < t) :
    family f ⟨t⟩ ht = ⋃ a : Fin t, forward f a.val '' Y₁ := by
  rw [(CriticalUnion.both f ⟨t⟩ ht).2]
  ext X
  constructor
  · intro h
    obtain ⟨a,ha,mem⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion.mpr ⟨⟨a,ha⟩,mem⟩
  · intro h
    obtain ⟨a,mem⟩ := Set.mem_iUnion.mp h
    exact Set.mem_iUnion₂.mpr ⟨a.val,a.isLt,mem⟩

theorem depth_finite (ht : 0 < t) : (family f ⟨t⟩ ht).Finite := by
  rw [generation_union f ht]
  exact Set.finite_iUnion fun _ => (seeds_finite f).image _

theorem count (ht : 0 < t) (pos : 0 < rho Q₁) :
    (family f ⟨t⟩ ht).ncard ≤ t * (Y₁).ncard ∧
    ((family f ⟨t⟩ ht).ncard = t * (Y₁).ncard ↔ Avoid f t) := by
  rw [generation_union f ht]
  obtain ⟨bound,iff⟩ := (criteria f t pos).2.2.2
  exact ⟨bound, iff.trans (avoid_iff f t pos).1.symm⟩

/-- One index per distinct shift. This is an existence result, not an
algorithm for discovering the critical components. -/
theorem enumerate : Nonempty (Fin (Y₁).ncard ≃ Y₁) := by
  letI := (seeds_finite f).fintype
  have val : (Subtype.val : Y₁ → Set (Line A)) '' Set.univ = Y₁ := by
    ext X
    exact ⟨by rintro ⟨x,_,rfl⟩; exact x.property,
      fun hx => ⟨⟨X,hx⟩, Set.mem_univ _, rfl⟩⟩
  have e := (Set.ncard_image_iff (s := (Set.univ : Set Y₁))
    (f := Subtype.val) (Set.toFinite _)).mpr Subtype.val_injective.injOn
  rw [val, Set.ncard_univ, Nat.card_eq_fintype_card] at e
  exact ⟨(Fintype.equivFinOfCardEq e.symm).symm⟩

/-- Correctness for any concrete table, independently of representative choice. -/
theorem test_iff (pos : 0 < rho Q₁)
    {V E : Fin t × Fin (Y₁).ncard → Type u}
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (V i)]
    (P : ∀ i, Graph (V i) (E i)) (b : ∀ i, E i → A)
    (cyc : ∀ i, (P i).cyclic Set.univ) (seed : Fin (Y₁).ncard ≃ Y₁)
    (spec : ∀ a : Fin t, ∀ i, presented (P (a,i)) (b (a,i)) = forward f a.val (seed i).val) :
    generationTest P b = true ↔ Avoid f t :=
  (LanguageDecision.orbit_client P b cyc f Y₁ seed spec).trans (avoid_iff f t pos).2.symm

/-- For every seed take one critical witness and use its cyclic window
graphs at all ages. The graph supplies its own finite enumerations. -/
theorem windows (X : Y₁) (j : ℕ) :
    ∃ (V E : Type u) (fv : Fintype V) (fe : Fintype E),
      letI := fv
      letI := fe
      ∃ (P : Graph V E) (b : E → A),
        P.cyclic Set.univ ∧ presented P b = forward f j X.val := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨D,hd,eq⟩ := X.property
  obtain ⟨cyc,spec,_⟩ := LabelsClosure.windows f D (critical_cyclic hd) j
  rw [eq]
  exact ⟨_,_,_,_,_,_,cyc,spec⟩

/-- At any fixed horizon the actual outputs supply all data required by
the finite language test. Choice is confined to providing the input data. -/
theorem finite_test (t : ℕ) (pos : 0 < rho Q₁) :
    ∃ (seed : Fin (Y₁).ncard ≃ Y₁) (V E : Fin t × Fin (Y₁).ncard → Type u)
      (fv : ∀ i, Fintype (V i)) (fe : ∀ i, Fintype (E i)) (dv : ∀ i, DecidableEq (V i)),
      letI := fv
      letI := fe
      letI := dv
      ∃ (P : ∀ i, Graph (V i) (E i)) (b : ∀ i, E i → A),
        (∀ i, (P i).cyclic Set.univ) ∧
        (∀ a : Fin t, ∀ i, presented (P (a,i)) (b (a,i)) = forward f a.val (seed i).val) ∧
        (generationTest P b = true ↔ Avoid f t) := by
  obtain ⟨seed⟩ := enumerate f
  choose V E fv fe P b cyc data using
    fun i : Fin t × Fin (Y₁).ncard => windows f (seed i.2) i.1.val
  let dv : ∀ i, DecidableEq (V i) := fun _ => Classical.typeDecidableEq _
  letI := fv
  letI := fe
  letI := dv
  have spec : ∀ a : Fin t, ∀ i, presented (P (a,i)) (b (a,i)) =
      forward f a.val (seed i).val := fun a i => data (a,i)
  exact ⟨seed,V,E,fv,fe,dv,P,b,cyc,spec,test_iff f pos P b cyc seed spec⟩

open P2A.JointTransfer (ringFamily)

/-- Both signed comparisons against depth one, at each positive depth
through t, on all widths tending to infinity. -/
def JointThrough (t : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ t →
    ((fun n => (Fib.collisions (ringFamily f n) ⟨r⟩ : ℝ) -
      r * (Fib.collisions (ringFamily f n) ⟨1⟩ : ℝ)) =o[atTop] (fun n : ℕ => rho Q₁ ^ n)) ∧
    ((fun n => (Fib.deficit (ringFamily f n) ⟨r⟩ : ℝ) -
      r * (Fib.deficit (ringFamily f n) ⟨1⟩ : ℝ)) =o[atTop] (fun n : ℕ => rho Q₁ ^ n))

/-- Return and Orbit. The analytical equivalence is a required argument. -/
theorem return_orbit (ht : 0 < t) (pos : 0 < rho Q₁)
    (bridge : JointThrough f t ↔ Avoid f t) :
    (JointThrough f t ↔ NoReturn f t) ∧
    (JointThrough f t ↔ Separate f t) ∧
    (family f ⟨t⟩ ht).ncard ≤ t * (Y₁).ncard ∧
    ((family f ⟨t⟩ ht).ncard = t * (Y₁).ncard ↔ JointThrough f t) := by
  obtain ⟨nr,sep⟩ := avoid_iff f t pos
  obtain ⟨bound,full⟩ := count f ht pos
  exact ⟨bridge.trans nr, bridge.trans sep, bound, full.trans bridge.symm⟩

theorem decide_joint (pos : 0 < rho Q₁) (bridge : JointThrough f t ↔ Avoid f t)
    {V E : Fin t × Fin (Y₁).ncard → Type u}
    [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (V i)]
    (P : ∀ i, Graph (V i) (E i)) (b : ∀ i, E i → A)
    (cyc : ∀ i, (P i).cyclic Set.univ) (seed : Fin (Y₁).ncard ≃ Y₁)
    (spec : ∀ a : Fin t, ∀ i, presented (P (a,i)) (b (a,i)) = forward f a.val (seed i).val) :
    generationTest P b = true ↔ JointThrough f t :=
  (test_iff f pos P b cyc seed spec).trans bridge.symm

/-- The horizon-one bridge itself is elementary. -/
theorem at_one (pos : 0 < rho Q₁) :
    JointThrough f 1 ∧ Avoid f 1 ∧ NoReturn f 1 ∧ Separate f 1 ∧
      (family f ⟨1⟩ Nat.zero_lt_one).ncard = (Y₁).ncard := by
  have avoid : Avoid f 1 := by
    intro j hj
    omega
  have joint : JointThrough f 1 := by
    intro r hr ht
    have e : r = 1 := by omega
    subst r
    constructor <;> simp only [Nat.cast_one, one_mul, sub_self] <;> exact isLittleO_zero _ _
  have bridge : JointThrough f 1 ↔ Avoid f 1 := ⟨fun _ => avoid, fun _ => joint⟩
  obtain ⟨nr,sep,_,full⟩ := return_orbit f (t := 1) (by decide) pos bridge
  exact ⟨joint,avoid,nr.mp joint,sep.mp joint,by simpa using full.mpr joint⟩

end P2A.OrbitAssembly
