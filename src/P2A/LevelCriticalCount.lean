import P2A.ComponentSum
import P2A.CriticalLift
import P2A.CriticalRoot

/-!
# The positive ambient root in a level

Positive traces determine the nonzero root multiset. A level therefore
retains the sum of the multisets of its entire cyclic components, including
repetitions across different components. No common period is needed.
-/

open P2A.Core P2A.ComponentSum P2A.CriticalLift
open scoped Classical Matrix.Norms.Operator

namespace P2A.LevelCriticalCount

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) (r : V → ℕ) (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x) (j : ℕ)

local notation "Z[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A

include hr in
/-- A finite multiset sum, so common nonzero roots are counted with repetition. -/
theorem nonzeroRoots_sum :
    TraceAssembly.nonzeroRoots Z[(G.induced {x | r x = j}).adj] =
      ∑ D : LevelClasses G r j, TraceAssembly.nonzeroRoots Z[(G.induced D.val.val).adj] := by
  let roots (D : LevelClasses G r j) := Z[(G.induced D.val.val).adj].charpoly.roots
  have discard (s : Finset (LevelClasses G r j)) :
      (∑ D ∈ s, roots D).filter (· ≠ 0) =
        ∑ D ∈ s, TraceAssembly.nonzeroRoots Z[(G.induced D.val.val).adj] := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert D s hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, Multiset.filter_add, ih]
      rfl
  rw [← discard Finset.univ]
  apply MatrixProbe.moments
  intro k
  have expand (s : Finset (LevelClasses G r j)) :
      ((∑ D ∈ s, roots D).map fun z => z ^ (k + 1)).sum =
        ∑ D ∈ s, ((Matrix.trace ((G.induced D.val.val).adj ^ (k + 1)) : ℕ) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert D s hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, Multiset.map_add, Multiset.sum_add, ih]
      exact congrArg (· + _) ((TraceAssembly.trace_pow Z[(G.induced D.val.val).adj]
        (k + 1)).symm.trans (IntegerFactor.trace_cast _ _))
  rw [expand, ← TraceAssembly.trace_pow, IntegerFactor.trace_cast,
    trace_components G r hr j (Nat.succ_pos k), Nat.cast_sum]

include hr in
/-- The level factor is the product in ℤ[X], with the empty product equal to one. -/
theorem factor_product :
    IntegerFactor.factor (G.induced {x | r x = j}).adj =
      ∏ D : LevelClasses G r j, IntegerFactor.factor (G.induced D.val.val).adj := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Polynomial.map_prod, IntegerFactor.map_factor, TraceAssembly.factor,
    nonzeroRoots_sum G r hr j]
  have expand (s : Finset (LevelClasses G r j)) :
      ((∑ D ∈ s, TraceAssembly.nonzeroRoots Z[(G.induced D.val.val).adj]).map
        fun z => Polynomial.X - Polynomial.C z).prod =
      ∏ D ∈ s, (IntegerFactor.factor (G.induced D.val.val).adj).map (Int.castRingHom ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert D s hs ih =>
      rw [Finset.sum_insert hs, Finset.prod_insert hs, Multiset.map_add, Multiset.prod_add,
        ih, IntegerFactor.map_factor]
      rfl
  exact expand Finset.univ

include hr in
/-- Multiplicities add at every complex point after removing the zero factors. -/
theorem rootMultiplicity_sum (z : ℂ) :
    ((IntegerFactor.factor (G.induced {x | r x = j}).adj).map
      (Int.castRingHom ℂ)).rootMultiplicity z =
      ∑ D : LevelClasses G r j, ((IntegerFactor.factor (G.induced D.val.val).adj).map
        (Int.castRingHom ℂ)).rootMultiplicity z := by
  rw [← Polynomial.count_roots, (IntegerFactor.factor_spec _).2.2, nonzeroRoots_sum G r hr j]
  have expand (s : Finset (LevelClasses G r j)) :
      (∑ D ∈ s, TraceAssembly.nonzeroRoots Z[(G.induced D.val.val).adj]).count z =
        ∑ D ∈ s, ((IntegerFactor.factor (G.induced D.val.val).adj).map
          (Int.castRingHom ℂ)).rootMultiplicity z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert D s hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs, Multiset.count_add, ih,
        ← Polynomial.count_roots, (IntegerFactor.factor_spec _).2.2]
  exact expand Finset.univ

/-- A cyclic class contributes once at the positive ambient root precisely
when its internal radius equals the ambient radius. -/
theorem contribution {S : Set V} (hS : G.cyclic S) (pos : 0 < rho G) :
    ((IntegerFactor.factor (G.induced S).adj).map (Int.castRingHom ℂ)).rootMultiplicity
      (rho G : ℂ) = if inside G S = rho G then 1 else 0 := by
  obtain ⟨ne, reach⟩ := InternalWalks.cyclic_inputs G hS
  letI : Nonempty S := ne
  have bound := inside_le hS.1
  rw [inside_induced] at bound ⊢
  exact CriticalRoot.rootMultiplicity (G.induced S).adj reach (rho G) pos bound

include hr in
/-- Count whole cyclic SCCs in the specified level, even if this level is empty
or its own spectral radius is strictly smaller than the ambient radius. -/
theorem level_rootMultiplicity (pos : 0 < rho G) :
    ((IntegerFactor.factor (G.induced {x | r x = j}).adj).map
      (Int.castRingHom ℂ)).rootMultiplicity (rho G : ℂ) =
      Fintype.card {D : LevelClasses G r j // inside G D.val.val = rho G} := by
  rw [rootMultiplicity_sum G r hr j, Fintype.card_subtype]
  refine Eq.trans (Finset.sum_congr rfl fun D _ => contribution G D.val.property pos) ?_
  rw [Finset.sum_boole, Nat.cast_id]

end P2A.LevelCriticalCount
