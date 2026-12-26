import P2A.PeripheralBlocks

/-! One sampled collision comparison detects the critical projections in every
compatible stack depth. Only the layer number is bounded by the sample. -/
namespace P2A.SamplePeriods
open P2A.Core Filter Asymptotics
open P2A.RingTrace (collisionSeq)
open P2A.CriticalSequence (R)
open P2A.UniformPeriods (Matched)

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The signed error uses all ring widths. Matching includes both bijectivity
on critical components and equality of their periods under projection. -/
theorem sample_iff_matched {p k T : ℕ} (hR : 0 < R f)
    (hp : 1 ≤ p) (hk : 2 ≤ k) (hT : T = p * k) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ))
      =o[atTop] (fun n => R f ^ n) ↔
    ∀ (t : Depth) (j : Layer t), j.val ≤ T → Matched f t j := by
  rw [PowerCClosure.sample_iff_through f hR hp hk hT]
  constructor
  · intro through
    have hpos : 1 ≤ T := by
      rw [hT]
      exact hp.trans (Nat.le_mul_of_pos_right p (by omega))
    exact (PeripheralBlocks.uniform f hpos hR).mp (through T hpos le_rfl)
  · intro matchedAll r hr hrt
    apply (PeripheralBlocks.uniform f hr hR).mpr
    exact fun t j hj => matchedAll t j (hj.trans hrt)

/-- One fixed failure excludes every sampling pair whose product reaches
the layer, including products equal to the layer itself. -/
theorem offending_layer (hR : 0 < R f) (t : Depth) (j : Layer t)
    (bad : ¬ Matched f t j) :
    ∀ p k : ℕ, 1 ≤ p → 2 ≤ k → j.val ≤ p * k →
      ¬ ((fun n : ℕ => (collisionSeq f ⟨p * k⟩ n : ℝ) -
          (k : ℝ) * (collisionSeq f ⟨p⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)) := by
  intro p k hp hk reaches sample
  exact bad ((sample_iff_matched f hR hp hk rfl).mp sample t j reaches)

end P2A.SamplePeriods
