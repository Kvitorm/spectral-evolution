import P2A.JointAssembly
import P2A.OrbitAssembly

open P2A.Core P2A.CriticalLift P2A.TwoSidedLabels
open P2A.CriticalSequence (R)
open P2A.CriticalImage (outputs)
open P2A.OrbitCancellation (forward)
open P2A.AvoidanceUpper (Avoid)
open P2A.CriticalUnion (family)
open P2A.LanguageDecision (generationTest)
open P2A.OrbitAssembly (JointThrough NoReturn Separate)

universe u

namespace P2A.JointOrbit

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) {t : ℕ}

/-- Endpoint avoidance restricts to the entire positive prefix, including
the comparison at j = 0 whenever the requested depth is at least two. -/
theorem through_iff (pos : 0 < R f) (ht : 0 < t) :
    JointThrough f t ↔ Avoid f t := by
  constructor
  · intro h
    have e := JointAssembly.joint f pos ht
    exact e.2.1.mp (e.1.mp (h t ht le_rfl))
  · intro avoid r hr rt
    have e := JointAssembly.joint f pos hr
    exact e.1.mpr (e.2.1.mpr (fun j hj => avoid j (hj.trans rt)))

/-- The normalizer counts distinct initial output shifts. -/
theorem orbit (pos : 0 < R f) (ht : 0 < t) :
    (JointThrough f t ↔ NoReturn f t) ∧
    (JointThrough f t ↔ Separate f t) ∧
    (family f ⟨t⟩ ht).ncard ≤ t * (outputs f).ncard ∧
    ((family f ⟨t⟩ ht).ncard = t * (outputs f).ncard ↔ JointThrough f t) :=
  OrbitAssembly.return_orbit f ht pos (through_iff f pos ht)

/-- Each distinct output gets exactly one index, irrespective of witnesses. -/
theorem unique_index (seed : Fin (outputs f).ncard ≃ outputs f)
    (X : Set (Line A)) (hx : X ∈ outputs f) : ∃! i, (seed i).val = X := by
  obtain ⟨i,hi⟩ := seed.surjective ⟨X,hx⟩
  have e : (seed i).val = X := congrArg Subtype.val hi
  exact ⟨i,e,fun j hj => seed.injective (Subtype.ext (hj.trans e.symm))⟩

/-- Classical selection supplies the finite cyclic presentations.
The Boolean test operates on the selected graphs at this fixed horizon. -/
theorem finite_joint (pos : 0 < R f) (ht : 0 < t) :
    ∃ (seed : Fin (outputs f).ncard ≃ outputs f)
      (V E : Fin t × Fin (outputs f).ncard → Type u)
      (fv : ∀ i, Fintype (V i)) (fe : ∀ i, Fintype (E i)) (dv : ∀ i, DecidableEq (V i)),
      letI := fv
      letI := fe
      letI := dv
      ∃ (P : ∀ i, Graph (V i) (E i)) (b : ∀ i, E i → A),
        (∀ i, (P i).cyclic Set.univ) ∧
        (∀ a : Fin t, ∀ i, presented (P (a,i)) (b (a,i)) = forward f a.val (seed i).val) ∧
        (∀ X ∈ outputs f, ∃! i, (seed i).val = X) ∧
        (generationTest P b = true ↔ JointThrough f t) := by
  obtain ⟨seed,V,E,fv,fe,dv,P,b,cyc,spec,test⟩ := OrbitAssembly.finite_test f t pos
  exact ⟨seed,V,E,fv,fe,dv,P,b,cyc,spec,unique_index f seed,
    test.trans (through_iff f pos ht).symm⟩

end P2A.JointOrbit
