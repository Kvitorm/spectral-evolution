import P2A.TopTransport
import P2A.LiteralLevelCount

/-!
# Critical components of a stack layer

Positive closed walks determine the ambient radius even when the two
presentations have different numbers of transient vertices. At positive
radius we count full stack SCCs, using the first differing row from the top.
-/

open P2A.Core P2A.ComponentSum P2A.CriticalLift
open scoped Classical Matrix.Norms.Operator P2A.TopTransport

namespace P2A.StackLevelCount

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]
  (f : Rule A) (t : Depth) (ht : 0 < t.val)

local notation "Q" => Iterate.Q f t ht
local notation "K" => Machine.pairGraph (Cascade.machine f t)
local notation "stackRank" => (fun q : Pair (Cascade.Stack f t) => Layer.val (CyclicLayer.layer f t q))
local notation "literalRank" => (fun p : Pair (f.Boundary t) => Layer.val (Merger.layer f t p))

/-- Transfer all positive traces by putting every vertex at rank zero.
Power zero would instead detect the total number of vertices. -/
theorem ambient_trace (n : ℕ) (hn : 0 < n) :
    Matrix.trace ((Q).adj ^ n) = Matrix.trace ((K).adj ^ n) := by
  have h := transfer_trace Q K (fun _ => 0) (fun _ => 0)
    (by intros; exact le_rfl) (by intros; exact le_rfl) 0 0
    (ConcreteDelay.correspondence f t ht)
    (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩) hn
    (fun C _ => (DelayAssembly.component_laws f t ht C
      (dl := inferInstance) (du := inferInstance)).internal.traces n hn)
  rw [InternalWalks.level_trace Q (fun _ => 0) (by intros; exact le_rfl) 0 n,
      InternalWalks.level_trace K (fun _ => 0) (by intros; exact le_rfl) 0 n] at h
  simpa [Matrix.trace] using h

/-- The ambient radii agree, including at zero. The limsup allows gaps
in the positive return lengths of periodic components. -/
theorem ambient_radius : rho Q = rho K := by
  unfold rho
  rw [← TraceGrowth.trace_limsup, ← TraceGrowth.trace_limsup]
  apply Filter.limsup_congr
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  rw [ambient_trace f t ht n hn]

/-- A critical stack SCC is already cyclic. In the reverse direction
the positive ambient radius supplies exactly the missing condition. -/
noncomputable def criticalEquiv (j : ℕ) (pos : 0 < rho K) :
    {S : Set (Pair (Cascade.Stack f t)) // Critical K S ∧ AtLevel stackRank j S} ≃
      {D : LevelClasses K stackRank j // inside K D.val.val = rho K} where
  toFun S := ⟨⟨⟨S.val, critical_cyclic S.property.1⟩, S.property.2⟩, S.property.1.2.2⟩
  invFun D := ⟨D.val.val.val, ⟨D.val.val.property.1, pos, D.property⟩, D.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The stack count at any compatible depth uses the factor at depth j
and the literal ambient radius. No positivity of the level is required. -/
theorem count (j : Layer t) (pos : 0 < rho Q) :
    Fintype.card {S : Set (Pair (Cascade.Stack f t)) //
      Critical K S ∧ AtLevel stackRank j.val S} =
      ((LayerTrace.H f j.val).map (Int.castRingHom ℂ)).rootMultiplicity (rho Q : ℂ) := by
  have eq := ambient_radius f t ht
  have posK : 0 < rho K := by rw [← eq]; exact pos
  have factor : IntegerFactor.factor ((K).induced {q | stackRank q = j.val}).adj =
      LayerTrace.H f j.val := by
    refine Eq.trans ?_ (LayerTrace.factor_level f t ht j)
    exact IntegerFactor.factor_eq _ _ fun n hn => (TopTransport.level_trace f t ht j n hn).symm
  have h := LevelCriticalCount.level_rootMultiplicity K stackRank
    (TopTransport.stack_reach f t) j.val posK
  rw [factor] at h
  rw [eq]
  exact (Fintype.card_congr (criticalEquiv f t j.val posK)).trans h.symm

/-- Compare the actual sets of critical SCCs by cardinality, without
choosing representatives or identifying the underlying vertex sets. -/
theorem count_eq_literal (j : Layer t) (pos : 0 < rho Q) :
    Fintype.card {S : Set (Pair (Cascade.Stack f t)) //
      Critical K S ∧ AtLevel stackRank j.val S} =
    Fintype.card {S : Set (Pair (f.Boundary t)) //
      Critical Q S ∧ AtLevel literalRank j.val S} :=
  (count f t ht j pos).trans (LiteralLevelCount.count f t ht j pos).symm

end P2A.StackLevelCount
