import P2A.TailLanguage
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-! Right recurrence on closed irreducible shifts, in spatial order. -/
namespace P2A.TransitivePoint
open P2A.Core P2A.Collar P2A.SoficPresentation P2A.TwoSidedLabels
open P2A.TailLanguage Filter Topology

universe u v w
variable {A : Type w} {Z : Set (Line A)} {n : ℕ}

/-- The union, inside Z, of cylinders starting at or beyond c. -/
def hits (Z : Set (Line A)) (v : Fin n → A) (c : ℤ) : Set Z :=
  {z | ∃ a : ℤ, c ≤ a ∧ readBlock n z.val a = v}

/-- Match the whole central interval and insert v past the chosen cutoff.
Both blocks are translated by the same amount. -/
theorem bridge (hi : ∀ d : ℤ, shift d '' Z = Z) (hr : Irreducible Z)
    {v : Fin n → A} (hv : v ∈ language n Z) (c : ℤ) (x : Z) (r : ℕ) :
    ∃ z ∈ hits Z v c, ∀ i : ℤ, i.natAbs ≤ r → z.val i = x.val i := by
  let m := r+r+1+c.toNat
  let u := readBlock m x.val (-(r : ℤ))
  have hu : Occurs Z (List.ofFn u) := ⟨m, x.val, x.property, -(r : ℤ), rfl⟩
  have hw : Occurs Z (List.ofFn v) := by
    obtain ⟨y, hy, b, he⟩ := hv
    exact ⟨n, y, hy, b, congrArg List.ofFn he⟩
  obtain ⟨b, _, k, y, hy, a, he⟩ := hr _ _ hu hw
  change List.ofFn (readBlock k y a) = List.ofFn u ++ b ++ List.ofFn v at he
  have len := congrArg List.length he
  simp only [List.length_append, List.length_ofFn] at len
  have hz : shift (a+r) y ∈ Z := (hi (a+r)) ▸ Set.mem_image_of_mem _ hy
  refine ⟨⟨_, hz⟩, ?_, ?_⟩
  · refine ⟨-(r : ℤ) + m + b.length, by dsimp [m]; omega, ?_⟩
    funext j
    have hj : m + b.length + j.val < (List.ofFn (readBlock k y a)).length := by
      rw [List.length_ofFn]
      omega
    have e := List.getElem_of_eq he (i := m + b.length + j.val) hj
    have happ : (List.ofFn u ++ b).length ≤ m + b.length + j.val := by
      simp only [List.length_append, List.length_ofFn]
      omega
    rw [List.getElem_ofFn, List.getElem_append_right happ, List.getElem_ofFn] at e
    simp only [List.length_append, List.length_ofFn, Nat.add_sub_cancel_left] at e
    change y (-(r : ℤ) + m + b.length + j.val + (a + r)) = v j
    change y (a + ((m + b.length + j.val : ℕ) : ℤ)) = v j at e
    rw [show -(r : ℤ) + m + b.length + j.val + (a + r) = a + ((m + b.length + j.val : ℕ) : ℤ) by omega]
    exact e
  · intro i hi'
    have hj : (i+r).toNat < (List.ofFn (readBlock k y a)).length := by
      rw [List.length_ofFn]
      dsimp [m] at len
      omega
    have e := List.getElem_of_eq he (i := (i+r).toNat) hj
    have hmid : (i+r).toNat < (List.ofFn u).length := by
      rw [List.length_ofFn]
      dsimp [m]
      omega
    have hleft : (i+r).toNat < (List.ofFn u ++ b).length := by
      rw [List.length_append]
      omega
    rw [List.getElem_ofFn, List.getElem_append_left hleft,
      List.getElem_append_left hmid, List.getElem_ofFn] at e
    change y (a + ((i+r).toNat : ℤ)) = x.val (-(r : ℤ) + ((i+r).toNat : ℤ)) at e
    rw [show a + ((i+r).toNat : ℤ) = i + (a+r) by omega,
        show -(r : ℤ) + ((i+r).toNat : ℤ) = i by omega] at e
    exact e

section Topology
variable [TopologicalSpace A] [DiscreteTopology A]

theorem hits_open (Z : Set (Line A)) (v : Fin n → A) (c : ℤ) :
    IsOpen (hits Z v c) := by
  have he : hits Z v c = ⋃ a : {a : ℤ // c ≤ a},
      {z : Z | readBlock n z.val a.val = v} := by
    ext z
    simp only [hits, Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩, fun ⟨a, h⟩ => ⟨a.val, a.property, h⟩⟩
  rw [he]
  apply isOpen_iUnion
  intro a
  have h : Continuous (fun z : Z => readBlock n z.val a.val) :=
    continuous_pi fun j => (continuous_apply (a.val + j.val)).comp continuous_subtype_val
  exact (isOpen_discrete ({v} : Set (Fin n → A))).preimage h

theorem hits_dense (hi : ∀ d : ℤ, shift d '' Z = Z) (hr : Irreducible Z)
    {v : Fin n → A} (hv : v ∈ language n Z) (c : ℤ) :
    Dense (hits Z v c) := by
  intro x
  choose z hz ha using bridge hi hr hv c x
  have ht : Tendsto z atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    exact (eventually_ge_atTop i.natAbs).mono (fun r h => ha r i h)
  exact mem_closure_of_tendsto ht (Eventually.of_forall hz)

variable [Fintype A]

/-- Simultaneous recurrence, indexed by lengths, admissible words and cutoffs. -/
theorem simultaneous (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hr : Irreducible Z) :
    Dense (⋂ n : ℕ, ⋂ v : language n Z, ⋂ c : ℤ, hits Z v.val c) := by
  classical
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hc.isCompact
  let I := Σ n : ℕ, language n Z × ℤ
  let U : I → Set Z := fun k => hits Z k.2.1.val k.2.2
  have hd : Dense (⋂ k : I, U k) :=
    dense_iInter_of_isOpen (f := U) (fun _ => hits_open _ _ _)
      (fun k => hits_dense hi hr k.2.1.property k.2.2)
  apply hd.mono
  intro x hx
  exact Set.mem_iInter.mpr fun n => Set.mem_iInter.mpr fun v =>
    Set.mem_iInter.mpr fun c => Set.mem_iInter.mp hx ⟨n, v, c⟩

theorem exists_point (hne : Z.Nonempty) (hc : IsClosed Z)
    (hi : ∀ d : ℤ, shift d '' Z = Z) (hr : Irreducible Z) :
    ∃ x, RightTransitive Z x := by
  letI : Nonempty Z := hne.to_subtype
  obtain ⟨x, hx⟩ := (simultaneous hc hi hr).nonempty
  exact ⟨x.val, x.property, fun n v hv c =>
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx n) ⟨v, hv⟩) c⟩

omit [Fintype A] in
theorem occurrence (hi : ∀ d : ℤ, shift d '' Z = Z) (hr : Irreducible Z)
    {v : Fin n → A} (hv : v ∈ language n Z) (c : ℤ) :
    IsOpen (hits Z v c) ∧ Dense (hits Z v c) :=
  ⟨hits_open Z v c, hits_dense hi hr hv c⟩

omit [Fintype A] [TopologicalSpace A] [DiscreteTopology A] in
theorem empty_hits (Z : Set (Line A)) (v : Fin 0 → A) (c : ℤ) :
    hits Z v c = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨c, le_rfl, funext fun j => Fin.elim0 j⟩

theorem dense_points (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (hr : Irreducible Z) : Dense {x : Z | RightTransitive Z x.val} := by
  apply (simultaneous hc hi hr).mono
  intro x hx
  exact ⟨x.property, fun n v hv c =>
    Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hx n) ⟨v, hv⟩) c⟩

/-- Closedness and invariance follow directly from a finite presentation. -/
theorem finite_shift (hf : FinitePresentation.{u,v,w} Z)
    (hne : Z.Nonempty) (hr : Irreducible Z) :
    (∃ x, RightTransitive Z x) ∧ Dense {x : Z | RightTransitive Z x.val} := by
  obtain ⟨V, E, iv, ie, G, l, rfl⟩ := hf
  letI : Fintype V := iv
  letI : Fintype E := ie
  have hc := closed_presented G l
  have hi := shift_image G l
  exact ⟨exists_point hne hc hi hr, dense_points hc hi hr⟩

theorem sofic (hs : IrreducibleSofic.{u,v,w} Z) :
    (∃ x, RightTransitive Z x) ∧ Dense {x : Z | RightTransitive Z x.val} :=
  finite_shift hs.finite hs.nonempty hs.irreducible

/-- One witness works for every closed invariant tail target and for
every fixed forward image, including the identity iterate. -/
theorem universal (hne : Z.Nonempty) (hc : IsClosed Z)
    (hi : ∀ d : ℤ, shift d '' Z = Z) (hr : Irreducible Z) :
    ∃ x, RightTransitive Z x ∧
      (∀ T : Set (Line A), IsClosed T → (∀ d : ℤ, shift d '' T = T) →
        ∀ b : ℤ, Tail T x b → Z ⊆ T) ∧
      (∀ (f : Rule A) (j : ℕ), RightTransitive (f.lineAt ⟨j⟩ '' Z) (f.lineAt ⟨j⟩ x)) := by
  obtain ⟨x, hx⟩ := exists_point hne hc hi hr
  exact ⟨x, hx, fun _ hT hI _ ht => subset_of_tail hT hI hx.2 ht,
    fun f j => image_transitive f j hx⟩

end Topology
end P2A.TransitivePoint
