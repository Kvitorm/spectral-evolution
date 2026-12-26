import P2A.LayerTrace
import P2A.LevelCriticalCount

/-!
# Critical components of a literal merger layer

The radius is always taken in the ambient pair graph. The layer may
have smaller radius, and the count uses entire vertex sets.
-/

open P2A.Core P2A.ComponentSum P2A.CriticalLift
open scoped Classical Matrix.Norms.Operator

namespace P2A.LiteralLevelCount

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]
  (f : Rule A) (t : Depth) (ht : 0 < t.val)

local notation "Q" => Iterate.Q f t ht
local notation "rank" => (fun q : Pair (Rule.Boundary f t) => Layer.val (Merger.layer f t q))

/-- The actual first merger is nonincreasing along every directed walk. -/
theorem rank_reach : ∀ ⦃x y⦄, (Q).reach x y → rank y ≤ rank x :=
  LayerTrace.layer_reach f t ht

/-- The induced matrix retains all parallel edges in the literal level. -/
theorem level_matrix (j : ℕ) :
    ((Q).induced {q | rank q = j}).adj = LayerTrace.levelAdj f t ht j := rfl

/-- Drop only the extra cyclicity witness. Criticality forces it even
for singleton components, since the ambient radius is positive. -/
noncomputable def criticalEquiv (j : ℕ) (pos : 0 < rho Q) :
    {S : Set (Pair (f.Boundary t)) // Critical Q S ∧ AtLevel rank j S} ≃
      {D : LevelClasses Q rank j // inside Q D.val.val = rho Q} where
  toFun S := ⟨⟨⟨S.val, critical_cyclic S.property.1⟩, S.property.2⟩, S.property.1.2.2⟩
  invFun D := ⟨D.val.val.val, ⟨D.val.val.property.1, pos, D.property⟩, D.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Count critical SCCs at any admissible layer by evaluating the
depth-j nonzero factor's root multiplicity at the positive ambient radius. -/
theorem count (j : Layer t) (pos : 0 < rho Q) :
    Fintype.card {S : Set (Pair (f.Boundary t)) // Critical Q S ∧ AtLevel rank j.val S} =
      ((LayerTrace.H f j.val).map (Int.castRingHom ℂ)).rootMultiplicity (rho Q : ℂ) := by
  have h := LevelCriticalCount.level_rootMultiplicity Q rank (rank_reach f t ht) j.val pos
  rw [level_matrix f t ht j.val, LayerTrace.factor_level f t ht j] at h
  exact (Fintype.card_congr (criticalEquiv f t ht j.val pos)).trans h.symm

end P2A.LiteralLevelCount
