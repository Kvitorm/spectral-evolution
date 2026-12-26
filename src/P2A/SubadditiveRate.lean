import Mathlib.Analysis.Subadditive

/-! Real rates of natural-valued sequences. The two inequalities are independent inputs. -/

open Filter Set Topology

namespace P2A.SubadditiveRate

/-- The normalized sequence converges to the infimum over positive indices.
The normalization at zero is retained for the height convention. -/
theorem tendsto_rate (h : ℕ → ℕ) (_h0 : h 0 = 0)
    (upper : ∀ s t, h (s + t) ≤ h s + h t) :
    Tendsto (fun n : ℕ => (h n : ℝ) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => (h n : ℝ) / n) '' Ici 1))) := by
  have sub : Subadditive (fun n => (h n : ℝ)) := by
    intro s t
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (upper s t)
  have lower : BddBelow (range fun n : ℕ => (h n : ℝ) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have conv := sub.tendsto_lim lower
  rw [Subadditive.lim] at conv
  exact conv

/-- The maximum lower bound alone forces monotonicity. -/
theorem monotone_of_max (h : ℕ → ℕ)
    (lower : ∀ s t, max (h s) (h t) ≤ h (s + t)) : Monotone h := by
  intro s t hst
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hst
  exact (le_max_left _ _).trans (lower s r)

end P2A.SubadditiveRate
