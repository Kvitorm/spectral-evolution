import P2A.ConvexClient

/-! Row numbers in the statement start at one. The actual cut starts at
a−1 and uses the common prefix to transform the input label. -/
namespace P2A.ConvexReview
open P2A.Core P2A.ComponentSum P2A.CriticalLift
open P2A.CriticalSequence (R c)
open P2A.LayerTrace (H P)
open P2A.StackDivisibility (depthMultiplicity)
open scoped Matrix.Norms.Operator P2A.TopTransport

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

theorem fits (t a r : ℕ) (ha : 1 ≤ a) (last : a+r-1 ≤ t) :
    a-1+r ≤ t := by omega

/-- The exact functions on vertices and named edges are part of the assertion. -/
def Projection (t r i : ℕ) (h : i+r ≤ t) : Prop :=
  letI : DecidablePred (· ∈ IntervalLift.kept f ⟨t⟩ ⟨r⟩ i h) := IntervalLift.keptDec f ⟨t⟩ ⟨r⟩ i h
  ∃ L : (IntervalLift.restricted f ⟨t⟩ ⟨r⟩ i h).Lift (Cascade.machine f ⟨r⟩).pairGraph,
    L.vertex = IntervalLift.vertex f ⟨t⟩ ⟨r⟩ i h ∧
    L.edge = IntervalLift.edge f ⟨t⟩ ⟨r⟩ i h

theorem interval (t a r : ℕ) (ha : 1 ≤ a) (hr : 1 ≤ r) (last : a+r-1 ≤ t) :
    (∀ q, q ∈ IntervalLift.kept f ⟨t⟩ ⟨r⟩ (a-1) (fits t a r ha last) ↔
      a ≤ (CyclicLayer.first f ⟨t⟩ q).val + 1 ∧
      (CyclicLayer.first f ⟨t⟩ q).val + 1 ≤ a+r-1) ∧
    Projection f t r (a-1) (fits t a r ha last) ∧ a ≤ t := by
  obtain ⟨mem,lift⟩ := (ConvexClient.convex f).1 ⟨t⟩ ⟨r⟩ (a-1) (fits t a r ha last)
  refine ⟨?_,lift,by omega⟩
  intro q
  rw [mem]
  change (a-1 ≤ (CyclicLayer.first f ⟨t⟩ q).val ∧
    (CyclicLayer.first f ⟨t⟩ q).val < a-1+r) ↔ _
  omega

/-! A. All divisibility statements use the integer factors. -/
theorem factors (j : ℕ) (hj : 1 ≤ j) :
    (H f j : Polynomial ℤ) ∣ H f (j+1) ∧
    (P f j : Polynomial ℤ)^2 ∣ P f (j-1) * P f (j+1) ∧
    ∀ z : ℂ, z ≠ 0 → 2 * depthMultiplicity f j z ≤
      depthMultiplicity f (j-1) z + depthMultiplicity f (j+1) z := by
  obtain ⟨_,h,p,m,_⟩ := ConvexClient.convex f
  exact ⟨h j hj,p j hj,m j hj⟩

theorem firstFactors :
    H f 1 ∣ H f 2 ∧ P f 0 = 1 ∧ P f 1 ^ 2 ∣ P f 2 ∧
    ∀ z : ℂ, z ≠ 0 → depthMultiplicity f 0 z = 0 ∧
      2 * depthMultiplicity f 1 z ≤ depthMultiplicity f 2 z := by
  obtain ⟨h,p,m⟩ := factors f 1 le_rfl
  change P f 1 ^ 2 ∣ P f 0 * P f 2 at p
  rw [LayerTrace.P_zero,one_mul] at p
  refine ⟨h,LayerTrace.P_zero f,p,?_⟩
  intro z hz
  have zero : depthMultiplicity f 0 z = 0 := by
    simp [depthMultiplicity,LayerTrace.P_zero]
  have e : 2 * depthMultiplicity f 1 z ≤
      depthMultiplicity f 0 z + depthMultiplicity f 2 z := m z hz
  rw [zero,zero_add] at e
  exact ⟨zero,e⟩

open scoped Classical

/-! B. The two ambient depths can be chosen independently. -/
noncomputable def stackCount (t j : ℕ) : ℕ :=
  Fintype.card {S : Set (Pair (Cascade.Stack f ⟨t⟩)) //
    Critical (Cascade.machine f ⟨t⟩).pairGraph S ∧
      AtLevel (fun q => (CyclicLayer.layer f ⟨t⟩ q).val) j S}

noncomputable def literalCount (s j : ℕ) (hs : 0 < s) : ℕ :=
  Fintype.card {S : Set (Pair (f.Boundary ⟨s⟩)) //
    Critical (Iterate.Q f ⟨s⟩ hs) S ∧
      AtLevel (fun q => (Merger.layer f ⟨s⟩ q).val) j S}

theorem compatible (pos : 0 < R f) (t s j : ℕ) (hj : 1 ≤ j)
    (ht : j ≤ t) (hs : j ≤ s) :
    stackCount f t j = c f j ∧ literalCount f s j (hj.trans hs) = c f j ∧
    1 ≤ c f j ∧ c f j ≤ c f (j+1) := by
  have counts := (ConvexClient.convex f).2.2.2.2 pos
  have left := counts ⟨t⟩ (hj.trans ht) ⟨j,hj,ht⟩
  have right := counts ⟨s⟩ (hj.trans hs) ⟨j,hj,hs⟩
  exact ⟨left.1,right.2.1,left.2.2⟩

/-! C. Two extreme cuts, with the same algebra and conditional counts. -/
theorem terminal (t : ℕ) (ht : 1 ≤ t) :
    (∀ q, q ∈ IntervalLift.kept f ⟨t⟩ ⟨1⟩ (t-1) (fits t t 1 ht (by omega)) ↔
      (CyclicLayer.first f ⟨t⟩ q).val + 1 = t) ∧
    Projection f t 1 (t-1) (by omega) := by
  obtain ⟨mem,lift,_⟩ := interval f t t 1 ht le_rfl (by omega)
  refine ⟨?_,lift⟩
  intro q
  rw [mem]
  omega

theorem whole (t : ℕ) (ht : 1 ≤ t) :
    (∀ q, q ∈ IntervalLift.kept f ⟨t⟩ ⟨t⟩ 0 (by change 0+t ≤ t; omega)) ∧
    Projection f t t 0 (Nat.zero_add t).le := by
  obtain ⟨mem,lift,_⟩ := interval f t 1 t le_rfl ht (by omega)
  refine ⟨?_,lift⟩
  intro q
  apply (mem q).mpr
  have h : (CyclicLayer.first f ⟨t⟩ q).val < t := (CyclicLayer.first f ⟨t⟩ q).isLt
  omega

theorem endpoints (t : ℕ) (ht : 1 ≤ t) :
    Projection f t 1 (t-1) (by omega) ∧ Projection f t t 0 (Nat.zero_add t).le ∧
    H f t ∣ H f (t+1) ∧ P f t ^ 2 ∣ P f (t-1) * P f (t+1) ∧
    (∀ z : ℂ, z ≠ 0 → 2 * depthMultiplicity f t z ≤
      depthMultiplicity f (t-1) z + depthMultiplicity f (t+1) z) ∧
    (0 < R f → ∀ j : ℕ, 1 ≤ j → j ≤ t →
      stackCount f t j = c f j ∧ literalCount f t j ht = c f j ∧
      1 ≤ c f j ∧ c f j ≤ c f (j+1)) := by
  obtain ⟨h,p,m⟩ := factors f t ht
  exact ⟨(terminal f t ht).2,(whole f t ht).2,h,p,m,
    fun pos j hj le => compatible f pos t t j hj le le⟩

end P2A.ConvexReview
