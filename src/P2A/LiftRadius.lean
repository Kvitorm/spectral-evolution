import P2A.NonresetGrowth

/-! Column pullback and global spectral radius for finite directed graph lifts. -/

open Matrix Filter P2A.Core
open scoped Topology Matrix.Norms.Operator
namespace P2A.LiftRadius

universe u v w z r

variable {V : Type u} {E : Type v} {W : Type w} {D : Type z}
  [Fintype V] [Fintype E] [Fintype W] [Fintype D]
  [DecidableEq V] [DecidableEq W]
  {G : Graph V E} {B : Graph W D} (L : G.Lift B)

/-- One step on a pulled-back column. Reindex outgoing edge names at
each fixed source. Parallel edges remain separate terms. -/
theorem pull_nat (f : W → ℕ) :
    G.adj *ᵥ (f ∘ L.vertex) = (B.adj *ᵥ f) ∘ L.vertex := by
  funext x
  change (∑ y, G.adj x y * (f ∘ L.vertex) y) =
    ∑ y, B.adj (L.vertex x) y * f y
  rw [Walks.outgoing, Walks.outgoing, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => L.edge e) ?_ ?_ ?_ ?_
  · intro e he
    have hs := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (L.source e).symm.trans
      (congrArg L.vertex hs)⟩
  · intro e he e' he' eq
    have hs := (Finset.mem_filter.mp he).2
    have hs' := (Finset.mem_filter.mp he').2
    exact (L.outgoing x (L.edge e) ((L.source e).symm.trans (congrArg L.vertex hs))).unique
      ⟨hs, rfl⟩ ⟨hs', eq.symm⟩
  · intro d hd
    obtain ⟨e, ⟨hs, he⟩, _⟩ := L.outgoing x d (Finset.mem_filter.mp hd).2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, he⟩
  · intro e _
    exact congrArg f (L.target e)

/-- Each base adjacency entry is the sum over its destination fiber
in any one lifted row. -/
theorem fiber_entry (x : V) (y : W) :
    ∑ i ∈ Finset.univ.filter (fun i => L.vertex i = y), G.adj x i =
      B.adj (L.vertex x) y := by
  have h := congrFun (pull_nat L (fun b => if b = y then 1 else 0)) x
  simpa [Matrix.mulVec, dotProduct, Function.comp_apply, mul_ite, Finset.sum_filter] using h

/-- The same equation for arbitrary semiring columns, including real
and complex columns. The edge multiplicities are cast from naturals. -/
theorem pull_cast {R : Type r} [Semiring R] (f : W → R) :
    (Nat.castRingHom R).mapMatrix G.adj *ᵥ (f ∘ L.vertex) =
      ((Nat.castRingHom R).mapMatrix B.adj *ᵥ f) ∘ L.vertex := by
  funext x
  change (∑ i, (G.adj x i : R) * f (L.vertex i)) =
    ∑ y, (B.adj (L.vertex x) y : R) * f y
  rw [← Finset.sum_fiberwise Finset.univ L.vertex]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← fiber_entry L x y, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

/-- Iteration of the one-step identity, including length zero. -/
theorem pull_pow (f : W → ℕ) (k : ℕ) :
    (G.adj ^ k) *ᵥ (f ∘ L.vertex) = ((B.adj ^ k) *ᵥ f) ∘ L.vertex := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' B.adj, ← Matrix.mulVec_mulVec, ih,
      pull_nat, Matrix.mulVec_mulVec]

theorem row_sum (k : ℕ) (x : V) :
    ∑ y, (G.adj ^ k) x y = ∑ y, (B.adj ^ k) (L.vertex x) y := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (pull_pow L (fun _ => 1) k) x

include L in
/-- Surjectivity provides at least one copy of each base row. The upper
constant stays positive even when the two vertex types are empty. -/
theorem total_bounds (k : ℕ) :
    (∑ i, ∑ j, (B.adj ^ k) i j) ≤ (∑ x, ∑ y, (G.adj ^ k) x y) ∧
    (∑ x, ∑ y, (G.adj ^ k) x y) ≤
      max 1 (Fintype.card V) * (∑ i, ∑ j, (B.adj ^ k) i j) := by
  let f := fun i => ∑ j, (B.adj ^ k) i j
  have h : (∑ x, ∑ y, (G.adj ^ k) x y) = ∑ x, f (L.vertex x) :=
    Finset.sum_congr rfl fun x _ => row_sum L k x
  rw [h]
  constructor
  · rw [← Finset.sum_fiberwise Finset.univ L.vertex]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨x, hx⟩ := L.onto i
    exact le_trans (le_of_eq (congrArg f hx.symm))
      (Finset.single_le_sum (f := fun v => f (L.vertex v))
        (s := Finset.univ.filter (fun v => L.vertex v = i)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
  · calc
      _ ≤ ∑ _x : V, ∑ i, f i := Finset.sum_le_sum fun x _ =>
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (L.vertex x))
      _ = Fintype.card V * ∑ i, f i := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

local notation "C[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A

include L in
/-- Transport the full root limit along the two bounds, with no
positivity assumption on either graph's spectral radius. -/
theorem radius_real :
    (spectralRadius ℂ C[G.adj]).toReal = (spectralRadius ℂ C[B.adj]).toReal := by
  let c := max 1 (Fintype.card V)
  have hc : 0 < c := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  apply tendsto_nhds_unique (NonresetGrowth.total_root G.adj)
  refine NonresetGrowth.root_transfer
    (fun k => ((∑ i, ∑ j, (B.adj ^ k) i j : ℕ) : ℝ))
    (fun k => ((∑ x, ∑ y, (G.adj ^ k) x y : ℕ) : ℝ))
    (c : ℝ) 1 (by exact_mod_cast hc) one_pos
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)
    ?_ ?_ (NonresetGrowth.total_root B.adj)
  · intro k
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (total_bounds L k).2
  · intro k
    rw [one_mul]
    exact Nat.cast_le.mpr (total_bounds L k).1

include L in
/-- The complex spectral radii of a finite directed lift and its base agree. -/
theorem lift_radius :
    spectralRadius ℂ C[G.adj] = spectralRadius ℂ C[B.adj] :=
  (ENNReal.toReal_eq_toReal (Positive.radius_ne_top G.adj)
    (Positive.radius_ne_top B.adj)).mp (radius_real L)

end P2A.LiftRadius
