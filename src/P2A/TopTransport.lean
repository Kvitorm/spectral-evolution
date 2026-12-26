import P2A.TopRestriction
import P2A.ComponentSum
import P2A.DelayAssembly
import P2A.LayerTrace

/-! Transfer positive closed-walk counts between the two inverse scans.
Only cyclic classes have to correspond. The two level graphs may have
different numbers of transient vertices. -/

namespace P2A.TopTransport
open P2A.Core P2A.ConcreteDelay
open scoped Classical

universe u v

/-- A change of presentation of an induced vertex set does not change
its trace. Membership decisions may be chosen independently. -/
theorem trace_congr {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Graph V E) (S T : Set V) [d : DecidablePred (· ∈ S)] [e : DecidablePred (· ∈ T)]
    (h : S = T) (n : ℕ) :
    Matrix.trace ((G.induced S).adj ^ n) = Matrix.trace ((G.induced T).adj ^ n) := by
  subst T
  cases Subsingleton.elim d e
  rfl

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- A direct equality decision for stacks. Open the TopTransport scope
to make it available when constructing induced matrix expressions. -/
scoped instance stackDecidable (g : Rule A) (d : Depth) : DecidableEq (Cascade.Stack g d) := by
  unfold Cascade.Stack
  infer_instance

/-- The common prefix can only grow along a stack walk. -/
theorem stack_reach ⦃x y : Pair (Cascade.Stack f t)⦄
    (h : (Cascade.machine f t).pairGraph.reach x y) :
    (CyclicLayer.layer f t y).val ≤ (CyclicLayer.layer f t x).val := by
  obtain ⟨_, ⟨w⟩⟩ := h
  exact CyclicLayer.layer_walk f t w

/-- Both cyclic classes have a witness, even when some other level is empty. -/
theorem matched (j : ℕ) (C : DelayCycles.Classes (Iterate.scan f t ht)) :
    ComponentSum.AtLevel (fun p => (Merger.layer f t p).val) j C.val ↔
    ComponentSum.AtLevel (fun q => (CyclicLayer.layer f t q).val) j
      (correspondence f t ht C).val := by
  obtain ⟨p, hp, _⟩ := C.property.2
  obtain ⟨q, hq, _⟩ := (correspondence f t ht C).property.2
  have h := (DelayAssembly.component_laws f t ht C).layers
  constructor
  · intro hC y hy
    exact (h p hp y hy).trans (hC p hp)
  · intro hD x hx
    exact (h x hx q hq).symm.trans (hD q hq)

/-- The induced literal and stack levels have identical positive traces.
Here j is the merger rank, counted from one, not the stack row index. -/
theorem level_trace (j : Layer t) (n : ℕ) (hn : 0 < n) :
    Matrix.trace (LayerTrace.levelAdj f t ht j.val ^ n) =
    Matrix.trace (((Cascade.machine f t).pairGraph.induced
      {q | (CyclicLayer.layer f t q).val = j.val}).adj ^ n) := by
  refine ComponentSum.transfer_trace (Iterate.Q f t ht) (Cascade.machine f t).pairGraph
    (fun p => (Merger.layer f t p).val) (fun q => (CyclicLayer.layer f t q).val)
    (LayerTrace.layer_reach f t ht) (stack_reach f t) j.val j.val
    (correspondence f t ht) (matched f t ht j.val) hn ?_
  intro C _
  exact (DelayAssembly.component_laws f t ht C).internal.traces n hn

/-- In rank t the stack test means that the very first row differs. -/
theorem top_trace (n : ℕ) (hn : 0 < n) :
    Matrix.trace (LayerTrace.levelAdj f t ht t.val ^ n) =
    Matrix.trace ((TopRestriction.graph f t ht).adj ^ n) := by
  refine (level_trace f t ht ⟨t.val, ht, le_rfl⟩ n hn).trans ?_
  apply trace_congr (Cascade.machine f t).pairGraph
  exact Set.ext fun q => (TopRestriction.mem_iff_layer f t ht q).symm

/-- The factor for the actual first-row restriction is the literal H at depth t. -/
theorem top_factor :
    IntegerFactor.factor (TopRestriction.graph f t ht).adj = LayerTrace.H f t.val := by
  rw [LayerTrace.H_pos f t.val ht]
  exact IntegerFactor.factor_eq _ _ fun n hn => (top_trace f t ht n hn).symm

end P2A.TopTransport
