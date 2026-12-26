import P2A.GapLaw
import P2A.LiftChains
import P2A.CyclicLayer

/-! From a finite-horizon link law to the maximum number of critical classes. -/
namespace P2A.GapMaximum

open P2A.Core P2A.CriticalLift P2A.LiftChains
open scoped Classical

universe u v

/-- The enumeration is constrained only at positions 1 through t.
The minimum uses the entire horizon, even when no link fits at t. -/
theorem graph_maximum {X : Type u} {E : Type v}
    [Fintype X] [Fintype E] [DecidableEq X] (G : Graph X E)
    (R : ℕ → ℕ → ℕ → Prop) (T t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T)
    (norm : ∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ d → d ≤ T →
      (R d i j ↔ R (j-i+1) 1 (j-i+1)))
    (comp : ∀ d i j k : ℕ, 1 ≤ i → i < j → j < k → k ≤ d → d ≤ T →
      R d i j → R d j k → R d i k)
    (C : ℕ → Set X)
    (crit : ∀ i, 1 ≤ i ∧ i ≤ t → Critical G (C i))
    (cover : ∀ D, Critical G D → ∃ i, (1 ≤ i ∧ i ≤ t) ∧ C i = D)
    (inj : ∀ i j, 1 ≤ i ∧ i ≤ t → 1 ≤ j ∧ j ≤ t → C i = C j → i = j)
    (order : ∀ i j, 1 ≤ i ∧ i ≤ t → 1 ≤ j ∧ j ≤ t →
      C i ≠ C j → G.reaches (C i) (C j) → i < j)
    (links : ∀ i j, 1 ≤ i → i < j → j ≤ t → (G.reaches (C i) (C j) ↔ R t i j)) :
    let m := if h : (GapLaw.gaps R T).Nonempty then
      1 + (t-1)/(GapLaw.gaps R T).min' h else 1
    maximum G = m ∧ (∀ cs, Chain G cs → cs.length ≤ m) ∧
      ∃ cs, cs ≠ [] ∧ Chain G cs ∧ cs.length = m := by
  let m := GapPacking.capacity (GapLaw.gaps R T) t
  obtain ⟨bound, xs, ne, valid, pairs, len⟩ := GapLaw.sharp R T norm comp ht fit
  let idx (D : Set X) := if hd : Critical G D then (cover D hd).choose else 0
  have inv (D : Set X) (hd : Critical G D) :
      (1 ≤ idx D ∧ idx D ≤ t) ∧ C (idx D) = D := by
    simp only [idx, dif_pos hd]
    exact (cover D hd).choose_spec
  have encode : ∀ cs, Chain G cs →
      (cs.map idx).Pairwise (fun i j => i < j ∧ R t i j) := by
    intro cs hc
    induction cs with
    | nil => exact .nil
    | cons D ds ih =>
      obtain ⟨hd, fresh, reach, tail⟩ := chain_cons.mp hc
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih tail⟩
      intro j hj
      obtain ⟨F, hf, rfl⟩ := List.mem_map.mp hj
      obtain ⟨vd, ed⟩ := inv D hd
      obtain ⟨vf, ef⟩ := inv F (tail.1 F hf)
      have diff : C (idx D) ≠ C (idx F) := by
        rw [ed, ef]
        exact fun e => fresh (e.symm ▸ hf)
      have step : G.reaches (C (idx D)) (C (idx F)) := by
        rw [ed, ef]
        exact reach F hf
      have lt := order _ _ vd vf diff step
      exact ⟨lt, (links _ _ vd.1 lt vf.2).mp step⟩
  have upper (cs) (hc : Chain G cs) : cs.length ≤ m := by
    have ok : ∀ i ∈ cs.map idx, 1 ≤ i ∧ i ≤ t := by
      intro i hi
      obtain ⟨D, hd, rfl⟩ := List.mem_map.mp hi
      exact (inv D (hc.1 D hd)).1
    simpa only [List.length_map] using bound (cs.map idx) ok (encode cs hc)
  have witness : Chain G (xs.map C) := by
    refine ⟨?_, ?_, ?_⟩
    · intro D hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      exact crit i (valid i hi)
    · change (xs.map C).Pairwise (· ≠ ·)
      apply List.pairwise_map.mpr
      apply pairs.imp_of_mem
      intro i j hi hj p
      exact fun eq => p.1.ne (inj i j (valid i hi) (valid j hj) eq)
    · apply List.pairwise_map.mpr
      apply pairs.imp_of_mem
      intro i j hi hj p
      exact (links i j (valid i hi).1 p.1 (valid j hj).2).mpr p.2
  have size : (xs.map C).length = m := (List.length_map C).trans len
  obtain ⟨cs, hc, eq⟩ := maximum_attained G
  exact ⟨Nat.le_antisymm (eq.ge.trans (upper cs hc)) (size.ge.trans (le_maximum witness)),
    upper, xs.map C, by simpa using ne, witness, size⟩

open P2A.Cascade P2A.CyclicLayer

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (C : ∀ d : ℕ, ℕ → Set (Pair (Stack f ⟨d⟩)))

/-- Actual reachability between the selected classes, before any normalization. -/
def stackLink (d i j : ℕ) : Prop :=
  (machine f ⟨d⟩).pairGraph.reaches (C d i) (C d j)

/-- At each valid position the selected class is exactly the unique critical
class meeting that first-difference row. Only the endpoint law is left as a
link premise. The strict order conclusion concerns distinct classes. -/
theorem stack_maximum (T : ℕ)
    (rows : ∀ d : ℕ, 1 ≤ d → d ≤ T → ∀ i : ℕ, 1 ≤ i → i ≤ d →
      ∀ D, (Critical (machine f ⟨d⟩).pairGraph D ∧
        ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i) ↔ D = C d i)
    (norm : ∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ d → d ≤ T →
      (stackLink f C d i j ↔ stackLink f C (j-i+1) 1 (j-i+1)))
    (t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T) :
    let G := (machine f ⟨t⟩).pairGraph
    let m := if h : (GapLaw.gaps (stackLink f C) T).Nonempty then
      1 + (t-1)/(GapLaw.gaps (stackLink f C) T).min' h else 1
    (∀ i j, 1 ≤ i ∧ i ≤ t → 1 ≤ j ∧ j ≤ t →
      C t i ≠ C t j → G.reaches (C t i) (C t j) → i < j) ∧
    maximum G = m ∧ (∀ cs, Chain G cs → cs.length ≤ m) ∧
      ∃ cs, cs ≠ [] ∧ Chain G cs ∧ cs.length = m := by
  let G := (machine f ⟨t⟩).pairGraph
  have spec (i : ℕ) (hi : 1 ≤ i ∧ i ≤ t) :=
    (rows t ht fit i hi.1 hi.2 (C t i)).mpr rfl
  have indexOf (i : ℕ) (hi : 1 ≤ i ∧ i ≤ t) (x) (hx : x ∈ C t i) :
      (first f ⟨t⟩ x).val + 1 = i := by
    obtain ⟨hc, y, hy, ey⟩ := spec i hi
    have e := layer_component f ⟨t⟩ hc.1 hx hy
    have bx := (first f ⟨t⟩ x).isLt
    have by' := (first f ⟨t⟩ y).isLt
    simp only [layer] at e
    omega
  have order (i j : ℕ) (hi : 1 ≤ i ∧ i ≤ t) (hj : 1 ≤ j ∧ j ≤ t)
      (ne : C t i ≠ C t j) (step : G.reaches (C t i) (C t j)) : i < j := by
    obtain ⟨x, hx, y, hy, _, ⟨w⟩⟩ := step
    have e := layer_walk f ⟨t⟩ w
    simp only [layer] at e
    have ix := indexOf i hi x hx
    have iy := indexOf j hj y hy
    have bx := (first f ⟨t⟩ x).isLt
    have by' := (first f ⟨t⟩ y).isLt
    have diff : i ≠ j := fun h => ne (congrArg (C t) h)
    omega
  refine ⟨order, graph_maximum G (stackLink f C) T t ht fit norm ?_ (C t)
    (fun i hi => (spec i hi).1) ?_ ?_ order (by intros; exact Iff.rfl)⟩
  · intro d i j k hi ij jk hk hd p q
    have mid := (rows d (by omega) hd j (by omega) (by omega) (C d j)).mpr rfl
    exact LiftChains.connect mid.1.1 p q
  · intro D hd
    obtain ⟨x, hx⟩ := LiftReach.scc_nonempty hd.1
    let i := (first f ⟨t⟩ x).val + 1
    have lo : 1 ≤ i := Nat.succ_le_succ (Nat.zero_le _)
    have up : i ≤ t := (first f ⟨t⟩ x).isLt
    exact ⟨i, ⟨lo, up⟩, ((rows t ht fit i lo up D).mp ⟨hd, x, hx, rfl⟩).symm⟩
  · intro i j hi hj eq
    obtain ⟨x, hx, ex⟩ := (spec i hi).2
    rw [eq] at hx
    exact ex.symm.trans (indexOf j hj x hx)

end P2A.GapMaximum
