import P2A.LiftReach

/-! Induced adjacency, internal walk counts, and the positive powers of cyclic classes. -/
namespace P2A.InternalWalks
open P2A.Core P2A.Walks P2A.PeriodSupport P2A.LiftReach

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- A walk with both endpoints inside cannot pass through an outside vertex. -/
def ReachConvex (S : Set V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → z ∈ S → G.reach x y → G.reach y z → y ∈ S

theorem level_convex (r : V → ℕ) (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x) (j : ℕ) :
    ReachConvex G {x | r x = j} := by
  intro x y z hx hz p q
  change r x = j at hx
  change r z = j at hz
  exact le_antisymm ((hr p).trans hx.le) (hz.ge.trans (hr q))

theorem scc_convex {S : Set V} (hS : G.isSCC S) : ReachConvex G S := by
  intro x y z hx hz p q
  exact mem_of_round_trip hS hx p (reach_trans G q (same_scc G hS hz hx))

section Restrict
variable (S : Set V) [DecidablePred (· ∈ S)]

/-- The same individual edge names index each retained adjacency entry. -/
def edgeEquiv (x z : S) :
    {e : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} //
      (G.induced S).src e = x ∧ (G.induced S).dst e = z} ≃
    {e : E // G.src e = x.val ∧ G.dst e = z.val} where
  toFun e := ⟨e.val.val, congrArg (fun t : S => t.val) e.property.1,
    congrArg (fun t : S => t.val) e.property.2⟩
  invFun e := ⟨⟨e.val, e.property.1.symm ▸ x.property, e.property.2.symm ▸ z.property⟩,
    Subtype.ext e.property.1, Subtype.ext e.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq V]
attribute [local instance] P2A.Walks.walkEnum

theorem adj_apply (x z : S) : (G.induced S).adj x z = G.adj x.val z.val := by
  have h := Fintype.card_congr (edgeEquiv G S x z)
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  exact h

theorem adj_submatrix :
    (G.induced S).adj = G.adj.submatrix (fun x : S => x.val) (fun x : S => x.val) :=
  Matrix.ext (adj_apply G S)

theorem pow_pos_iff (x z : V) (n : ℕ) :
    0 < (G.adj ^ n) x z ↔ Nonempty (G.Walk x z n) := by
  rw [pow_apply, Fintype.card_pos_iff]

omit [DecidablePred (· ∈ S)] in
/-- An omitted intermediate index would give a walk leaving and returning to S. -/
theorem outside_zero (hS : ReachConvex G S) (n : ℕ) (x z : S) (y : V) (hy : y ∉ S) :
    G.adj x.val y * (G.adj ^ n) y z.val = 0 := by
  by_contra h
  have hp : 0 < (G.adj ^ 1) x.val y := by
    rw [pow_one]
    exact Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
  have hq := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
  exact hy (hS x.property z.property ⟨1, (pow_pos_iff G _ _ _).mp hp⟩
    ⟨n, (pow_pos_iff G _ _ _).mp hq⟩)

/-- Convexity makes restriction commute with every natural power. -/
theorem pow_apply_induced (hS : ReachConvex G S) (n : ℕ) (x z : S) :
    ((G.induced S).adj ^ n) x z = (G.adj ^ n) x.val z.val := by
  induction n generalizing x with
  | zero => simp [Matrix.one_apply, Subtype.ext_iff]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    apply Fintype.sum_of_injective (fun y : S => y.val) Subtype.val_injective
    · intro y hy
      exact outside_zero G S hS n x z y fun h => hy ⟨⟨y, h⟩, rfl⟩
    · intro y
      rw [adj_apply, ih]

theorem pow_submatrix (hS : ReachConvex G S) (n : ℕ) :
    (G.induced S).adj ^ n =
      (G.adj ^ n).submatrix (fun x : S => x.val) (fun x : S => x.val) :=
  Matrix.ext (pow_apply_induced G S hS n)

/-- A guarded sum over the original vertex type, including at length zero. -/
theorem trace_induced (hS : ReachConvex G S) (n : ℕ) :
    Matrix.trace ((G.induced S).adj ^ n) =
      ∑ x : V, if x ∈ S then (G.adj ^ n) x x else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  apply Fintype.sum_of_injective (fun x : S => x.val) Subtype.val_injective
  · intro x hx
    exact if_neg fun h => hx ⟨⟨x, h⟩, rfl⟩
  · intro x
    rw [pow_apply_induced G S hS, if_pos x.property]

end Restrict

section Classes
variable [DecidableEq V]

theorem level_pow (r : V → ℕ) (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x)
    (j n : ℕ) (x z : {v : V // r v = j}) :
    ((G.induced {v | r v = j}).adj ^ n) x z = (G.adj ^ n) x.val z.val :=
  pow_apply_induced G _ (level_convex G r hr j) n x z

theorem level_trace (r : V → ℕ) (hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x) (j n : ℕ) :
    Matrix.trace ((G.induced {v | r v = j}).adj ^ n) =
      ∑ x : V, if r x = j then (G.adj ^ n) x x else 0 :=
  trace_induced G _ (level_convex G r hr j) n

variable {S : Set V} [DecidablePred (· ∈ S)]

theorem scc_pow (hS : G.isSCC S) (n : ℕ) (x z : S) :
    ((G.induced S).adj ^ n) x z = (G.adj ^ n) x.val z.val :=
  pow_apply_induced G S (scc_convex G hS) n x z

theorem scc_trace (hS : G.isSCC S) (n : ℕ) :
    Matrix.trace ((G.induced S).adj ^ n) =
      ∑ x : V, if x ∈ S then (G.adj ^ n) x x else 0 :=
  trace_induced G S (scc_convex G hS) n

/-- Visiting a positive closed walk en route also handles equal endpoints. -/
theorem cyclic_positive (h : G.cyclic S) :
    ∀ i j : S, ∃ n : ℕ, 0 < n ∧ 0 < ((G.induced S).adj ^ n) i j := by
  intro i j
  obtain ⟨hS, c, hc, k, ⟨loop⟩⟩ := h
  obtain ⟨a, ⟨p⟩⟩ := same_scc G hS i.property hc
  obtain ⟨b, ⟨q⟩⟩ := same_scc G hS hc j.property
  refine ⟨a + (k + 1) + b, by omega, ?_⟩
  rw [scc_pow G hS, pow_pos_iff]
  exact ⟨P2A.PeriodSupport.append G (P2A.PeriodSupport.append G p loop) q⟩

/-- Both index nonemptiness and the positive-power hypothesis. -/
theorem cyclic_inputs (h : G.cyclic S) :
    Nonempty S ∧ ∀ i j : S, ∃ n : ℕ, 0 < n ∧ 0 < ((G.induced S).adj ^ n) i j :=
  ⟨(scc_nonempty h.1).to_subtype, cyclic_positive G h⟩

end Classes

/-- Any positive walk inside one full class produces a positive return. -/
theorem cyclic_of_walk {S : Set V} (hS : G.isSCC S) {x z : V} (hx : x ∈ S) (hz : z ∈ S)
    {n : ℕ} (hn : 0 < n) (p : G.Walk x z n) : G.cyclic S := by
  obtain ⟨m, ⟨q⟩⟩ := same_scc G hS hz hx
  refine ⟨hS, x, hx, n + m - 1, ?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n + m)]
  exact ⟨P2A.PeriodSupport.append G p q⟩

theorem acyclic_singleton {S : Set V} (hS : G.isSCC S) (h : ¬ G.cyclic S) :
    ∃ x, S = {x} := by
  obtain ⟨x, hx⟩ := scc_nonempty hS
  refine ⟨x, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨n, ⟨p⟩⟩ := same_scc G hS hy hx
    cases n with
    | zero => cases p; rfl
    | succ k => exact (h (cyclic_of_walk G hS hy hx (Nat.succ_pos k) p)).elim
  · rintro (rfl : y = x)
    exact hx

theorem acyclic_zero [DecidableEq V] {S : Set V} [DecidablePred (· ∈ S)]
    (hS : G.isSCC S) (h : ¬ G.cyclic S) : (G.induced S).adj = 0 := by
  ext i j
  change (G.induced S).adj i j = 0
  rw [adj_apply]
  by_contra ne
  have hp : 0 < (G.adj ^ 1) i.val j.val := by rw [pow_one]; exact Nat.pos_of_ne_zero ne
  obtain ⟨p⟩ := (pow_pos_iff G _ _ _).mp hp
  exact h (cyclic_of_walk G hS i.property j.property (by decide : 0 < 1) p)

end P2A.InternalWalks
