import P2A.DelayCycles
import P2A.InternalWalks
import P2A.IntegerFactor

/-! Marked returns and the internal spectrum of a cyclic component. -/

noncomputable section

namespace P2A.DelayTrace
open P2A.Core P2A.DelayCycles

variable {S T A : Type*} [DecidableEq S] [DecidableEq T]
  [Fintype S] [Fintype A] [Fintype T]

/-- A marked start in the component together with its entire returning word. -/
abbrev Marked (m : Machine S A) (C : Classes m) (n : ℕ) :=
  {z : Pair S × Word A ⟨n⟩ //
    z.1 ∈ C.val ∧ act m (List.ofFn z.2) z.1.val = z.1.val}

/-- The adjacency is the induced graph's own adjacency, including all edge names. -/
theorem trace_card (m : Machine S A) (C : Classes m) [DecidablePred (· ∈ C.val)] (n : ℕ) :
    Matrix.trace ((m.pairGraph.induced C.val).adj ^ n) = Fintype.card (Marked m C n) := by
  rw [InternalWalks.scc_trace m.pairGraph C.property.1]
  unfold Marked
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ C.val
  · simp only [hp, if_true, true_and, ClosedPairs.entry_count, ClosedPairs.hits,
      act, Machine.run, Prod.ext_iff]
  · simp [hp]

variable (m : Machine S A) (k : Machine T A) (R : S → T)
    (step : ∀ s a, R (m.step s a) = k.step (R s) a)
    (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hm : ∀ s w, m.run (k := ⟨d⟩) s w = B (R s) w)
    (hk : ∀ u w, k.run (k := ⟨d⟩) u w = R (B u w))
    (C : Classes m)

/-- Projection keeps the whole word and its marked phase. -/
theorem project_unique {n : ℕ} (x : Marked m C n) :
    ∃! y : Marked k (correspondence m k R step d B hm hk C) n, Projects R x.val.1 y.val.1 ∧ x.val.2 = y.val.2 := by
  obtain ⟨q, e⟩ := projects_of_loop m R d B hm (loop_of_mem m C.property x.property.1)
  have hq : q ∈ (correspondence m k R step d B hm hk C).val := by
    rw [correspondence_val]
    exact ⟨x.val.1, x.property.1, e⟩
  have fixed : act k (List.ofFn x.val.2) q.val = q.val := by
    unfold Projects at e
    rw [← e, ← project_act m k R step, x.property.2]
  refine ⟨⟨(q,x.val.2), hq, fixed⟩, ⟨e,rfl⟩, ?_⟩
  rintro y ⟨f,h⟩
  exact Subtype.ext (Prod.ext (Subtype.ext (f.symm.trans e)) h.symm)

/-- In the reverse direction the marked word must have positive length. -/
theorem lift_unique {n : ℕ} (hn : 0 < n) (y : Marked k (correspondence m k R step d B hm hk C) n) :
    ∃! x : Marked m C n, Projects R x.val.1 y.val.1 ∧ x.val.2 = y.val.2 := by
  have hv : 0 < (List.ofFn y.val.2).length := by
    rw [List.length_ofFn]
    exact hn
  obtain ⟨p, ⟨e, f⟩, uniq⟩ :=
    lift_word m k R step d B hm hk (q := y.val.1) hv y.property.2
  have lp : Loop m p := (loop_iff m p).mpr ⟨_,hv,f⟩
  have hp := (mem_image_iff m k R step d B hm C.property lp e).mp y.property.1
  refine ⟨⟨(p,y.val.2), hp, f⟩, ⟨e,rfl⟩, ?_⟩
  rintro x ⟨a,b⟩
  exact Subtype.ext (Prod.ext (uniq x.val.1 ⟨a, by rw [← b]; exact x.property.2⟩) b)

/-- The bijection is on marked returns. Different words may select different lifts. -/
def markedEquiv (n : ℕ) (hn : 0 < n) : Marked m C n ≃ Marked k (correspondence m k R step d B hm hk C) n where
  toFun x := (project_unique m k R step d B hm hk C x).exists.choose
  invFun y := (lift_unique m k R step d B hm hk C hn y).exists.choose
  left_inv x := by
    let h := project_unique m k R step d B hm hk C x
    let g := lift_unique m k R step d B hm hk C hn h.exists.choose
    exact g.unique g.exists.choose_spec h.exists.choose_spec
  right_inv y := by
    let h := lift_unique m k R step d B hm hk C hn y
    let g := project_unique m k R step d B hm hk C h.exists.choose
    exact g.unique g.exists.choose_spec h.exists.choose_spec

theorem markedEquiv_spec (n : ℕ) (hn : 0 < n) (x : Marked m C n) :
    Projects R x.val.1 ((markedEquiv m k R step d B hm hk C n hn) x).val.1 ∧
    x.val.2 = ((markedEquiv m k R step d B hm hk C n hn) x).val.2 :=
  (project_unique m k R step d B hm hk C x).exists.choose_spec

variable [DecidablePred (· ∈ C.val)] [DecidablePred (· ∈ (correspondence m k R step d B hm hk C).val)]

/-- All positive traces agree on the actual induced adjacencies. -/
theorem internal_trace (n : ℕ) (hn : 0 < n) :
    Matrix.trace ((m.pairGraph.induced C.val).adj ^ n) =
      Matrix.trace ((k.pairGraph.induced (correspondence m k R step d B hm hk C).val).adj ^ n) := by
  rw [trace_card m C n, trace_card k (correspondence m k R step d B hm hk C) n]
  exact Fintype.card_congr (markedEquiv m k R step d B hm hk C n hn)

/-- Remove exactly the zero-root powers of X from both integer characteristic polynomials. -/
theorem internal_factor :
    IntegerFactor.factor (m.pairGraph.induced C.val).adj =
      IntegerFactor.factor (k.pairGraph.induced (correspondence m k R step d B hm hk C).val).adj :=
  IntegerFactor.factor_eq _ _ (internal_trace m k R step d B hm hk C)

/-- Equality of the complex nonzero roots as multisets, retaining algebraic multiplicities. -/
theorem internal_spectrum :
    TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix
      (m.pairGraph.induced C.val).adj) =
    TraceAssembly.nonzeroRoots ((Nat.castRingHom ℂ).mapMatrix
      (k.pairGraph.induced (correspondence m k R step d B hm hk C).val).adj) := by
  rw [← (IntegerFactor.factor_spec (m.pairGraph.induced C.val).adj).2.2,
      ← (IntegerFactor.factor_spec (k.pairGraph.induced (correspondence m k R step d B hm hk C).val).adj).2.2,
      internal_factor m k R step d B hm hk C]

end P2A.DelayTrace
