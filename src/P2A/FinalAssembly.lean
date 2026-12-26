import P2A.JointAge
import P2A.JointOrbit
import P2A.NonresetOrder
import P2A.ProjectedAge
import P2A.ReturnObstruction
import P2A.SampleHeight
import P2A.SamplePeriods
import P2A.StablePeriodReview

/-! Link the analytical fixed-depth criterion to the cardinality of
the family of distinct output shifts. -/
namespace P2A.FinalAssembly
open P2A.Core
open P2A.CriticalSequence (R)
open P2A.CriticalImage (outputs)
open P2A.CriticalUnion (family)
open P2A.OrbitAssembly (JointThrough)

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

theorem jointOrbit {T : ℕ} (pos : 0 < R f) (ht : 1 ≤ T) :
    (JointAssembly.Joint f T ↔ JointThrough f T) ∧
    (family f ⟨T⟩ ht).ncard ≤ T * (outputs f).ncard ∧
    ((family f ⟨T⟩ ht).ncard = T * (outputs f).ncard ↔ JointAssembly.Joint f T) := by
  have a := JointAssembly.joint f pos ht
  have bridge := (a.1.trans a.2.1).trans (JointOrbit.through_iff f pos ht).symm
  obtain ⟨_, _, bound, maximal⟩ := JointOrbit.orbit f pos ht
  exact ⟨bridge, bound, maximal.trans bridge.symm⟩

end P2A.FinalAssembly
