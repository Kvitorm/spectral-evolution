import P2A.StackLevelCount
import P2A.CriticalSequence

/-!
# Interval lifts, convex multiplicities and critical counts

Rows are numbered from zero at the output end. The stack layer of a pair
whose first differing row is k is t − k. The reference radius is always
that of the depth-one literal scan. Only the count clause needs it positive.
-/

namespace P2A.ConvexClient

open P2A.Core P2A.ComponentSum P2A.CriticalLift
open P2A.CriticalSequence (R c)
open P2A.LayerTrace (H P)
open P2A.StackDivisibility (depthMultiplicity)
open scoped Classical Matrix.Norms.Operator P2A.TopTransport

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The induced vertex set is exactly the half-open interval test on
the first differing row, including the empty interval case. -/
theorem mem_interval (t r : Depth) (i : ℕ) (h : i + r.val ≤ t.val)
    (q : Pair (Cascade.Stack f t)) :
    q ∈ IntervalLift.kept f t r i h ↔
      i ≤ (CyclicLayer.first f t q).val ∧ (CyclicLayer.first f t q).val < i + r.val := by
  change IntervalLift.Keep f t r i h q.val.1 q.val.2 ↔ _
  rw [IntervalLift.keep_iff]
  constructor
  · rintro ⟨pre, k, _, hk, ne⟩
    refine ⟨(CyclicLayer.prefix_iff f t q i).mp pre, lt_of_not_ge fun he => ?_⟩
    exact ne ((CyclicLayer.prefix_iff f t q (i + r.val)).mpr he k hk)
  · rintro ⟨lo, hi⟩
    exact ⟨(CyclicLayer.prefix_iff f t q i).mpr lo, CyclicLayer.first f t q,
      lo, hi, CyclicLayer.first_diff f t q⟩

/-- Both counts are cardinalities of whole ambient critical SCCs.
The index j is a literal merger time and a stack layer, not a row number. -/
theorem counts (hR : 0 < R f) (t : Depth) (ht : 0 < t.val) (j : Layer t) :
    Fintype.card {S : Set (Pair (Cascade.Stack f t)) //
      Critical (Cascade.machine f t).pairGraph S ∧
        AtLevel (fun q => (CyclicLayer.layer f t q).val) j.val S} = c f j.val ∧
    Fintype.card {S : Set (Pair (f.Boundary t)) //
      Critical (Iterate.Q f t ht) S ∧
        AtLevel (fun q => (Merger.layer f t q).val) j.val S} = c f j.val ∧
    1 ≤ c f j.val ∧ c f j.val ≤ c f (j.val + 1) := by
  have radius : rho (Iterate.Q f t ht) = R f := RingGrowth.rho_eq_one f t ht
  have pos := lt_of_lt_of_eq hR radius.symm
  have literal := CriticalSequence.count f hR t ht j
  exact ⟨(StackLevelCount.count_eq_literal f t ht j pos).trans literal,
    literal, CriticalSequence.bounds f hR j.val j.pos⟩

/-- A single interface for all the clauses. The interval projection is fixed
on vertices and named edges. The supplied lift includes unique outgoing
edge lifting at every source. Polynomial assertions are in ℤ[X]. -/
theorem convex :
    (∀ (t r : Depth) (i : ℕ) (h : i + r.val ≤ t.val),
      (∀ q, q ∈ IntervalLift.kept f t r i h ↔
        i ≤ (CyclicLayer.first f t q).val ∧ (CyclicLayer.first f t q).val < i + r.val) ∧
      ∃ L : (IntervalLift.restricted f t r i h).Lift (Cascade.machine f r).pairGraph,
        L.vertex = IntervalLift.vertex f t r i h ∧ L.edge = IntervalLift.edge f t r i h) ∧
    (∀ j : ℕ, 0 < j → H f j ∣ H f (j + 1)) ∧
    (∀ j : ℕ, 0 < j → P f j ^ 2 ∣ P f (j - 1) * P f (j + 1)) ∧
    (∀ j : ℕ, 0 < j → ∀ z : ℂ, z ≠ 0 →
      2 * depthMultiplicity f j z ≤
        depthMultiplicity f (j - 1) z + depthMultiplicity f (j + 1) z) ∧
    (0 < R f → ∀ (t : Depth) (ht : 0 < t.val) (j : Layer t),
      Fintype.card {S : Set (Pair (Cascade.Stack f t)) //
        Critical (Cascade.machine f t).pairGraph S ∧
          AtLevel (fun q => (CyclicLayer.layer f t q).val) j.val S} = c f j.val ∧
      Fintype.card {S : Set (Pair (f.Boundary t)) //
        Critical (Iterate.Q f t ht) S ∧
          AtLevel (fun q => (Merger.layer f t q).val) j.val S} = c f j.val ∧
      1 ≤ c f j.val ∧ c f j.val ≤ c f (j.val + 1)) := by
  exact ⟨fun t r i h => ⟨mem_interval f t r i h, IntervalLift.lift f t r i h, rfl, rfl⟩,
    ConvexBridge.H_dvd f, ConvexBridge.P_sq_dvd f,
    ConvexBridge.multiplicity_convex f, counts f⟩

end P2A.ConvexClient
