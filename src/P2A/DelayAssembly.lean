import P2A.ConcreteDelay
import P2A.CyclicLayer
import P2A.DelayTrace

/-! Delay transfer for a literal inverse scan and its cascade at the same depth. -/

noncomputable section
namespace P2A.DelayAssembly

open P2A.Core P2A.ConcreteDelay Module LinearMap

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- Actual outgoing adjacency operators, the two pullback branches, and the
    nonzero primary conjugacies given by that same linear map. -/
structure OperatorLaws : Prop where
  literal : Q f t ht = Matrix.toLin' ((Nat.castRingHom ℂ).mapMatrix (Iterate.Q f t ht).adj)
  stack : K f t = Matrix.toLin' ((Nat.castRingHom ℂ).mapMatrix (Cascade.machine f t).pairGraph.adj)
  zero : ∀ (v : DelayOperator.Space (Cascade.Stack f t)) (p : Pair (f.Boundary t)),
    Cascade.R f t p.val.1 = Cascade.R f t p.val.2 → Pi f t v p = 0
  pull : ∀ (v : DelayOperator.Space (Cascade.Stack f t)) (p : Pair (f.Boundary t))
    (h : Cascade.R f t p.val.1 ≠ Cascade.R f t p.val.2),
    Pi f t v p = v ⟨(Cascade.R f t p.val.1, Cascade.R f t p.val.2), h⟩
  commutes : (Q f t ht).comp (Pi f t) = (Pi f t).comp (K f t)
  kernel : ker (Pi f t) ≤ ker (K f t ^ (f.span * t.val))
  image : range (Q f t ht ^ (f.span * t.val)) ≤ range (Pi f t)
  nullities : ∀ z : ℂ, z ≠ 0 → ∀ j : ℕ,
    finrank ℂ (ker ((K f t - z • 1) ^ j)) = finrank ℂ (ker ((Q f t ht - z • 1) ^ j))
  conjugacy : ∀ z : ℂ, z ≠ 0 →
    ∃ e : (K f t).maxGenEigenspace z ≃ₗ[ℂ] (Q f t ht).maxGenEigenspace z,
      ∀ x : (K f t).maxGenEigenspace z,
        (e x : DelayOperator.Space (f.Boundary t)) = Pi f t x.val ∧
        e (DelayLinear.primaryEnd (K f t) z x) = DelayLinear.primaryEnd (Q f t ht) z (e x)

theorem operator_laws : OperatorLaws f t ht where
  literal := Q_adj f t ht
  stack := K_adj f t
  zero := Pi_zero f t
  pull := Pi_of_ne f t
  commutes := intertwine f t ht
  kernel := ker_le f t ht
  image := range_le f t ht
  nullities := fun _ hz => nullity f t ht hz
  conjugacy := fun _ hz => primary f t ht hz

/-- Compare the two induced adjacencies with fixed membership instances. -/
structure Internal {S T B : Type u} [Fintype S] [Fintype T] [Fintype B]
    [DecidableEq S] [DecidableEq T] (m : Machine S B) (k : Machine T B)
    (L : DelayCycles.Classes m) (U : DelayCycles.Classes k)
    [DecidablePred (· ∈ L.val)] [DecidablePred (· ∈ U.val)] : Prop where
  traces : ∀ n : ℕ, 0 < n →
    Matrix.trace ((m.pairGraph.induced L.val).adj ^ n) =
    Matrix.trace ((k.pairGraph.induced U.val).adj ^ n)
  factor : IntegerFactor.factor (m.pairGraph.induced L.val).adj =
    IntegerFactor.factor (k.pairGraph.induced U.val).adj
  spectrum : TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix
      (m.pairGraph.induced L.val).adj) =
    TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix
      (k.pairGraph.induced U.val).adj)

variable (C : DelayCycles.Classes (Iterate.scan f t ht))

/-- Both induced graphs use the chosen membership instances throughout.
    The two layer witnesses can be chosen independently. -/
structure ComponentLaws [DecidablePred (· ∈ C.val)]
    [DecidablePred (· ∈ (correspondence f t ht C).val)] : Prop where
  image : (correspondence f t ht C).val = DelayCycles.image (Cascade.R f t) C.val
  projects : ∀ p ∈ C.val, ∃ q ∈ (correspondence f t ht C).val,
    DelayCycles.Projects (Cascade.R f t) p q
  reaches : ∀ D : DelayCycles.Classes (Iterate.scan f t ht),
    (Iterate.Q f t ht).reaches C.val D.val ↔
    (Cascade.machine f t).pairGraph.reaches (correspondence f t ht C).val
      (correspondence f t ht D).val
  lengths : DelayCycles.lengths (Iterate.scan f t ht) C =
    DelayCycles.lengths (Cascade.machine f t) (correspondence f t ht C)
  period : DelayCycles.period (Iterate.scan f t ht) C =
    DelayCycles.period (Cascade.machine f t) (correspondence f t ht C)
  layers : ∀ p ∈ C.val, ∀ q ∈ (correspondence f t ht C).val,
    (CyclicLayer.layer f t q).val = (Merger.layer f t p).val
  internal : Internal (Iterate.scan f t ht) (Cascade.machine f t) C (correspondence f t ht C)

theorem component_laws [dl : DecidablePred (· ∈ C.val)]
    [du : DecidablePred (· ∈ (correspondence f t ht C).val)] : ComponentLaws f t ht C where
  image := class_image f t ht C
  projects := fun _ hp => projects_of_mem f t ht C hp
  reaches := reaches_iff f t ht C
  lengths := lengths_eq f t ht C
  period := period_eq f t ht C
  layers := by
    intro p hp q hq
    rw [class_image f t ht C] at hq
    exact CyclicLayer.image_layer f t ht C.property hp hq
  internal := {
    traces := @DelayTrace.internal_trace _ _ _ _ _ _ _ _
      (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
      (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
      (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C dl du
    factor := @DelayTrace.internal_factor _ _ _ _ _ _ _ _
      (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
      (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
      (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C dl du
    spectrum := @DelayTrace.internal_spectrum _ _ _ _ _ _ _ _
      (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
      (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
      (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C dl du
  }

/-- One concrete equivalence simultaneously preserves all cyclic component data.
    The global conclusion also holds when there are no cyclic components. -/
theorem delay :
    OperatorLaws f t ht ∧ Function.Bijective (correspondence f t ht) ∧
    ∀ (D : DelayCycles.Classes (Iterate.scan f t ht))
      [DecidablePred (· ∈ D.val)] [DecidablePred (· ∈ (correspondence f t ht D).val)],
      ComponentLaws f t ht D :=
  ⟨operator_laws f t ht, (correspondence f t ht).bijective,
    fun D _ _ => component_laws f t ht D⟩

end P2A.DelayAssembly
end
