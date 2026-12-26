import P2A.StackRecovery
import P2A.LiteralRecovery
import P2A.DelayCycles
import P2A.DelayOperator

/-! Full pair operators and cyclic classes of the literal and cascaded inverse scans. -/

noncomputable section
namespace P2A.ConcreteDelay

open P2A.Core Module LinearMap

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- Pull back functions on ordered distinct pairs, with zero extension on the diagonal. -/
def Pi : DelayOperator.Space (Cascade.Stack f t) →ₗ[ℂ] DelayOperator.Space (f.Boundary t) :=
  DelayOperator.pull (Cascade.R f t)

theorem Pi_apply (v : DelayOperator.Space (Cascade.Stack f t)) (p : Pair (f.Boundary t)) :
    Pi f t v p = DelayOperator.extend v (Cascade.R f t p.val.1) (Cascade.R f t p.val.2) :=
  rfl

theorem Pi_zero (v : DelayOperator.Space (Cascade.Stack f t)) (p : Pair (f.Boundary t))
    (h : Cascade.R f t p.val.1 = Cascade.R f t p.val.2) : Pi f t v p = 0 := by
  rw [Pi_apply, h, DelayOperator.extend_diag]

theorem Pi_of_ne (v : DelayOperator.Space (Cascade.Stack f t)) (p : Pair (f.Boundary t))
    (h : Cascade.R f t p.val.1 ≠ Cascade.R f t p.val.2) :
    Pi f t v p = v ⟨(Cascade.R f t p.val.1, Cascade.R f t p.val.2), h⟩ := by
  rw [Pi_apply, DelayOperator.extend, dif_pos h]

/-- Full literal and stack operators on complex columns. -/
abbrev Q : End ℂ (DelayOperator.Space (f.Boundary t)) :=
  DelayOperator.op (Iterate.scan f t ht)

abbrev K : End ℂ (DelayOperator.Space (Cascade.Stack f t)) :=
  DelayOperator.op (Cascade.machine f t)

theorem Q_adj :
    Q f t ht = Matrix.toLin' ((Nat.castRingHom ℂ).mapMatrix (Iterate.Q f t ht).adj) :=
  rfl

theorem K_adj :
    K f t = Matrix.toLin' ((Nat.castRingHom ℂ).mapMatrix (Cascade.machine f t).pairGraph.adj) :=
  rfl

/-- Count every label word separately, also when several give the same endpoint. -/
theorem Q_pow_apply (n : ℕ) (v : DelayOperator.Space (f.Boundary t)) (p : Pair (f.Boundary t)) :
    ((Q f t ht ^ n) v) p = ∑ w : Word A ⟨n⟩, DelayOperator.extend v
      ((Iterate.scan f t ht).run p.val.1 w) ((Iterate.scan f t ht).run p.val.2 w) :=
  DelayOperator.pow_apply (Iterate.scan f t ht) n v p

theorem K_pow_apply (n : ℕ) (v : DelayOperator.Space (Cascade.Stack f t))
    (p : Pair (Cascade.Stack f t)) :
    ((K f t ^ n) v) p = ∑ w : Word A ⟨n⟩, DelayOperator.extend v
      ((Cascade.machine f t).run p.val.1 w) ((Cascade.machine f t).run p.val.2 w) :=
  DelayOperator.pow_apply (Cascade.machine f t) n v p

/-- Both directions of recovery use the very same word, delay and decoder. -/
theorem delay :
    (Q f t ht).comp (Pi f t) = (Pi f t).comp (K f t) ∧
    ker (Pi f t) ≤ ker (K f t ^ (f.span * t.val)) ∧
    range (Q f t ht ^ (f.span * t.val)) ≤ range (Pi f t) :=
  DelayOperator.delay (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht)

theorem intertwine : (Q f t ht).comp (Pi f t) = (Pi f t).comp (K f t) :=
  (delay f t ht).1

include ht in
theorem ker_le : ker (Pi f t) ≤ ker (K f t ^ (f.span * t.val)) :=
  (delay f t ht).2.1

theorem range_le : range (Q f t ht ^ (f.span * t.val)) ≤ range (Pi f t) :=
  (delay f t ht).2.2

variable {z : ℂ}

theorem shifted_bijective (hz : z ≠ 0) (j : ℕ) :
    Function.Bijective (DelayLinear.kernelMap (Q f t ht) (K f t) (Pi f t)
      (intertwine f t ht) z j) :=
  (DelayOperator.shifted (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) hz j).1

theorem nullity (hz : z ≠ 0) (j : ℕ) :
    finrank ℂ (ker ((K f t - z • 1) ^ j)) = finrank ℂ (ker ((Q f t ht - z • 1) ^ j)) :=
  (DelayOperator.shifted (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) hz j).2

/-- The restriction of Pi realizes the conjugacy at each nonzero scalar. -/
theorem primary (hz : z ≠ 0) :
    ∃ e : (K f t).maxGenEigenspace z ≃ₗ[ℂ] (Q f t ht).maxGenEigenspace z,
      ∀ x : (K f t).maxGenEigenspace z,
        (e x : DelayOperator.Space (f.Boundary t)) = Pi f t x.val ∧
        e (DelayLinear.primaryEnd (K f t) z x) = DelayLinear.primaryEnd (Q f t ht) z (e x) :=
  DelayOperator.primary (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) hz

/-- A bijection on cyclic strongly connected classes. -/
def correspondence :
    DelayCycles.Classes (Iterate.scan f t ht) ≃ DelayCycles.Classes (Cascade.machine f t) :=
  DelayCycles.correspondence (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht)

variable (C D : DelayCycles.Classes (Iterate.scan f t ht))

theorem class_image :
    (correspondence f t ht C).val = DelayCycles.image (Cascade.R f t) C.val :=
  DelayCycles.correspondence_val (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C

theorem mem_image (q : Pair (Cascade.Stack f t)) :
    q ∈ (correspondence f t ht C).val ↔ ∃ p ∈ C.val, DelayCycles.Projects (Cascade.R f t) p q :=
  Iff.rfl

/-- On a cyclic class every literal pair really has a distinct projected endpoint. -/
theorem projects_of_mem {p : Pair (f.Boundary t)} (hp : p ∈ C.val) :
    ∃ q ∈ (correspondence f t ht C).val, DelayCycles.Projects (Cascade.R f t) p q := by
  obtain ⟨q, hq⟩ := DelayCycles.projects_of_loop (Iterate.scan f t ht) (Cascade.R f t)
    (f.span * t.val) (Cascade.reconstruct f t) (LiteralRecovery.hm f t ht)
    (DelayCycles.loop_of_mem _ C.property hp)
  exact ⟨q, (mem_image f t ht C q).mpr ⟨p, hp, hq⟩, hq⟩

theorem reaches_iff :
    (Iterate.Q f t ht).reaches C.val D.val ↔
    (Cascade.machine f t).pairGraph.reaches (correspondence f t ht C).val
      (correspondence f t ht D).val :=
  DelayCycles.reaches_iff (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C D

theorem lengths_eq :
    DelayCycles.lengths (Iterate.scan f t ht) C =
    DelayCycles.lengths (Cascade.machine f t) (correspondence f t ht C) :=
  DelayCycles.lengths_eq (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C

theorem period_eq :
    DelayCycles.period (Iterate.scan f t ht) C =
    DelayCycles.period (Cascade.machine f t) (correspondence f t ht C) :=
  DelayCycles.period_eq (Iterate.scan f t ht) (Cascade.machine f t) (Cascade.R f t)
    (Cascade.R_step f t ht) (f.span * t.val) (Cascade.reconstruct f t)
    (LiteralRecovery.hm f t ht) (StackRecovery.hk f t ht) C

end P2A.ConcreteDelay
end
