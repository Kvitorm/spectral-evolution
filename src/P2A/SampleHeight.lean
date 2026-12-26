import P2A.PowerCClosure
import P2A.JordanGap
import P2A.ConvexReview

/-! One width asymptotic at the sampled depths yields a finite Jordan law. -/
namespace P2A.SampleHeight
open P2A.Core Filter Asymptotics
open P2A.RingTrace (collisionSeq)
open P2A.CriticalSequence (R c)
open P2A.SingleGap (Gap selector)
open P2A.JordanGap (height)
open P2A.LayerTrace (H P)
open P2A.StackDivisibility (depthMultiplicity)
open scoped Classical Topology Matrix.Norms.Operator P2A.TopTransport

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  {p k T : ℕ} (hR : 0 < R f) (one : c f 1 = 1)
  (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k)
  (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
    (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n))

include hR one hp hk hT small

theorem counts : JordanGap.Counts f T := by
  have eq := (PowerCClosure.peripheral_data f hR hp hk hT small).2.1
  exact fun j hj fit => (eq j hj fit).trans one

theorem layers : JordanGap.Layers f T ∧ JordanGap.LiteralLayers f T := by
  have stack := (JordanGap.diagonal_iff f hR T).mpr (counts f hR one hp hk hT small)
  exact ⟨stack, (JordanGap.literal_iff f hR T).mpr stack⟩

theorem transport :
    (∀ t i g : ℕ, 1 ≤ i → 0 < g → i+g ≤ t → t ≤ T →
      (GapMaximum.stackLink f (selector f) t i (i+g) ↔ Gap f g)) ∧
    (∀ a b : ℕ, Gap f a → Gap f b → a+b < T → Gap f (a+b)) := by
  have stack := (layers f hR one hp hk hT small).1
  exact ⟨JordanGap.place f hR T stack, JordanGap.add f hR T stack⟩

theorem horizon : JordanGap.Horizon f T :=
  JordanGap.horizon f hR T (layers f hR one hp hk hT small).1

/-- Any observation above one forces a first jump, possibly at T itself. -/
theorem recover (s : ℕ) (fit : s ≤ T) (seen : 1 < height f s) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ s ∧ height f j = 2 ∧
      (∀ t, 1 ≤ t → t < j → height f t = 1) ∧
      Gap f (j-1) ∧ (∀ g, g < T → Gap f g → j-1 ≤ g) ∧
      ∀ t, 1 ≤ t → t ≤ T → height f t = 1+(t-1)/(j-1) := by
  have hs : 1 ≤ s := by
    by_contra bad
    rw [show s = 0 by omega, JordanGap.zero] at seen
    omega
  rcases horizon f hR one hp hk hT small with ⟨_,flat⟩ | ⟨d,pos,lt,gap,least,law⟩
  · rw [flat s hs fit] at seen
    omega
  · have early : ∀ t, 1 ≤ t → t < d+1 → height f t = 1 := by
      intro t ht le
      rw [law t ht (by omega), Nat.div_eq_of_lt (show t-1 < d by omega), Nat.add_zero]
    have bound : d+1 ≤ s := by
      by_contra bad
      rw [early s hs (by omega)] at seen
      omega
    have jump : height f (d+1) = 2 := by
      rw [law (d+1) (by omega) lt, Nat.add_sub_cancel, Nat.div_self pos]
    refine ⟨d+1, by omega, bound, jump, early, ?_⟩
    rw [Nat.add_sub_cancel]
    exact ⟨gap, least, law⟩

/-- Conversely a specified first observation above one fixes the denominator. -/
theorem identify (j : ℕ) (fit : j ≤ T) (jump : 1 < height f j)
    (before : ∀ t, 1 ≤ t → t < j → height f t ≤ 1) :
    2 ≤ j ∧ height f j = 2 ∧ Gap f (j-1) ∧
      (∀ g, g < T → Gap f g → j-1 ≤ g) ∧
      ∀ t, 1 ≤ t → t ≤ T → height f t = 1+(t-1)/(j-1) := by
  obtain ⟨i,hi,le,e,_,rest⟩ := recover f hR one hp hk hT small j fit jump
  have eq : i = j := by
    by_contra bad
    have := before i (by omega) (by omega)
    omega
  subst i
  exact ⟨hi,e,rest⟩

/-- The convex inequalities use the next polynomial even at t = T.
The Jordan assertion and the one-class conclusion stop at T. -/
theorem atDepth (t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T) :
    JordanGap.Horizon f T ∧
    height f t = JordanHeight.index (JordanHeight.shift (Iterate.Q f ⟨t⟩ ht)) ∧
    ConvexReview.Projection f t 1 (t-1) (by omega) ∧
    ConvexReview.Projection f t t 0 (Nat.zero_add t).le ∧
    H f t ∣ H f (t+1) ∧ P f t ^ 2 ∣ P f (t-1) * P f (t+1) ∧
    (∀ z : ℂ, z ≠ 0 → 2 * depthMultiplicity f t z ≤
      depthMultiplicity f (t-1) z + depthMultiplicity f (t+1) z) ∧
    ∀ j, 1 ≤ j → j ≤ t →
      ConvexReview.stackCount f t j = 1 ∧ ConvexReview.literalCount f t j ht = 1 ∧
      c f j = 1 ∧ c f j ≤ c f (j+1) := by
  obtain ⟨last,whole,h,pdiv,m,comp⟩ := ConvexReview.endpoints f t ht
  refine ⟨horizon f hR one hp hk hT small, JordanGap.literal f t ht,
    last,whole,h,pdiv,m,?_⟩
  intro j hj le
  obtain ⟨a,b,_,mono⟩ := comp hR j hj le
  have eq := counts f hR one hp hk hT small j hj (le.trans fit)
  exact ⟨a.trans eq,b.trans eq,eq,mono⟩

end P2A.SampleHeight
