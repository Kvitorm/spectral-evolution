import P2A.LiteralLevelCount
import P2A.LayerMultiplicity
import P2A.RingGrowth

/-!
# Critical counts in literal merger layers

We use the ambient radius at depth one throughout. At that depth the
entire nonzero factor is the first layer factor. A peripheral root thus
occurs in a cyclic block of that layer. Its modulus forces criticality,
even when the root obtained from the spectrum is not positive real.
-/

open P2A.Core P2A.ComponentSum P2A.CriticalLift
open scoped Classical Matrix.Norms.Operator

namespace P2A.CriticalSequence

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The real spectral radius of the depth-one literal pair graph. -/
noncomputable def R : ℝ := rho (Iterate.Q f ⟨1⟩ (by decide))

/-- The numerical sequence. Its counting interpretation needs positive radius
and a positive index. -/
noncomputable def c (j : ℕ) : ℕ := LayerMultiplicity.m f j (R f : ℂ)

/-- Count whole critical components, including periodic ones, by first merger. -/
theorem count (hR : 0 < R f) (t : Depth) (ht : 0 < t.val) (j : Layer t) :
    Fintype.card {S : Set (Pair (f.Boundary t)) //
      Critical (Iterate.Q f t ht) S ∧
      AtLevel (fun q => (Merger.layer f t q).val) j.val S} = c f j.val := by
  have he : rho (Iterate.Q f t ht) = R f := RingGrowth.rho_eq_one f t ht
  have hp : 0 < rho (Iterate.Q f t ht) := lt_of_lt_of_eq hR he.symm
  rw [LiteralLevelCount.count f t ht j hp, he]
  rfl

/-- Positive ambient radius supplies the initial component, without any
hypothesis on the period or on the multiplicity of the first factor. -/
theorem initial (hR : 0 < R f) : 1 ≤ c f 1 := by
  let t : Depth := ⟨1⟩
  have ht : 0 < t.val := Nat.zero_lt_one
  let G := Iterate.Q f t ht
  let r := fun q : Pair (f.Boundary t) => (Merger.layer f t q).val
  have full : IntegerFactor.factor G.adj = LayerTrace.H f 1 := by
    have h := LayerTrace.P_succ f 0
    rw [LayerTrace.P_zero, one_mul] at h
    exact (LayerTrace.P_pos f 1 Nat.zero_lt_one).symm.trans h
  obtain ⟨z, hz, hn⟩ := TraceGrowth.root_at_radius
    ((Nat.castRingHom ℂ).mapMatrix G.adj) hR
  change ‖z‖ = rho G at hn
  have nz : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_eq hR hn.symm)
  have hits : 0 < ((IntegerFactor.factor G.adj).map
      (Int.castRingHom ℂ)).rootMultiplicity z := by
    rw [← Polynomial.count_roots, (IntegerFactor.factor_spec _).2.2]
    exact Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨hz, nz⟩)
  rw [full, LayerTrace.H_pos f 1 Nat.zero_lt_one] at hits
  have split := LevelCriticalCount.rootMultiplicity_sum G r
    (LiteralLevelCount.rank_reach f t ht) 1 z
  have total := lt_of_lt_of_eq hits split
  let j : Layer t := ⟨1, Nat.zero_lt_one, le_rfl⟩
  change 0 < c f j.val
  rw [← count f hR t ht j]
  apply Fintype.card_pos_iff.mpr
  by_contra empty
  apply total.ne'
  refine Finset.sum_eq_zero fun D _ => ?_
  rw [← Polynomial.count_roots, (IntegerFactor.factor_spec _).2.2]
  apply Multiset.count_eq_zero_of_notMem
  intro mem
  have lower : rho G ≤ inside G D.val.val := by
    rw [inside_induced, ← hn]
    exact TraceGrowth.root_bound _ z (Multiset.mem_filter.mp mem).1
  have eq := le_antisymm (inside_le D.val.property.1) lower
  exact empty ⟨⟨D.val.val, ⟨D.val.property.1, hR, eq⟩, D.property⟩⟩

/-- At every positive index the count is positive and cannot decrease. -/
theorem bounds (hR : 0 < R f) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ c f j ∧ c f j ≤ c f (j + 1) := by
  have nz : (R f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  exact ⟨LayerMultiplicity.m_pos f j hj _ nz (initial f hR),
    LayerMultiplicity.m_mono f j (j + 1) hj (Nat.le_succ j) _ nz⟩

end P2A.CriticalSequence
