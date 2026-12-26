import P2A.LiftRadius
import P2A.LiftReach

/-! Restricted spectral comparison for finite directed lifts.
Rows are sources. All multiplicities count edge names. -/

open Matrix P2A.Core
open scoped Matrix.Norms.Operator
namespace P2A.BlockComparison

universe u v w z

local notation "R[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) A
local notation "Z[" A "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) A
local notation "r[" A "]" => ENNReal.toReal (spectralRadius ℂ Z[A])

section Matrices
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J] [DecidableEq J]

/-- Multiplicity in one row over a single destination fiber. -/
def fiberSum (U : Matrix I I ℕ) (p : I → J) (x : I) (y : J) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => p i = y), U x i

/-- Collect terms of the real matrix action by destination. -/
theorem pull_row [DecidableEq I] (U : Matrix I I ℕ) (p : I → J) (f : J → ℝ) (x : I) :
    (R[U] *ᵥ (f ∘ p)) x = ∑ y, (fiberSum U p x y : ℝ) * f y := by
  change (∑ i, (U x i : ℝ) * f (p i)) = _
  rw [← Finset.sum_fiberwise Finset.univ p]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fiberSum, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

variable [DecidableEq I] [Nonempty I] [Nonempty J]

/-- No surjectivity hypothesis on p. Each positive-length reach condition
includes returns from an index to itself. -/
theorem compare_blocks (U : Matrix I I ℕ) (V : Matrix J J ℕ) (p : I → J)
    (hu : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (U ^ n) i j)
    (hv : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (V ^ n) i j)
    (bound : ∀ x y, fiberSum U p x y ≤ V (p x) y) :
    r[U] ≤ r[V] ∧ (r[U] = r[V] ↔ ∀ x y, fiberSum U p x y = V (p x) y) := by
  obtain ⟨_, _, _, a, _, ha, _, left⟩ := Positive.positive_eigenvectors U hu
  obtain ⟨_, _, b, _, hb, _, right, _⟩ := Positive.positive_eigenvectors V hv
  let f := b ∘ p
  have hf : ∀ x, 0 < f x := fun x => hb (p x)
  have row (x : I) : (∑ y, (V (p x) y : ℝ) * b y) = r[V] * f x :=
    congrFun right (p x)
  by_cases eq : ∀ x y, fiberSum U p x y = V (p x) y
  · have eig : R[U] *ᵥ f = r[V] • f := by
      funext x
      exact (pull_row U p b x).trans ((Finset.sum_congr rfl
        (fun y _ => by rw [eq x y])).trans (row x))
    have pos : 0 < a ⬝ᵥ f :=
      Finset.sum_pos (fun x _ => mul_pos (ha x) (hf x)) Finset.univ_nonempty
    have h := Matrix.dotProduct_mulVec a R[U] f
    rw [eig, left, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
    have e : r[U] = r[V] := (mul_right_cancel₀ pos.ne' h).symm
    exact ⟨e.le, iff_of_true e eq⟩
  · have terms (x y) :
        (fiberSum U p x y : ℝ) * b y ≤ (V (p x) y : ℝ) * b y :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound x y)) (hb y).le
    have weak (x : I) : (R[U] *ᵥ f) x ≤ r[V] * f x := by
      rw [← row x]
      exact (pull_row U p b x).le.trans (Finset.sum_le_sum fun y _ => terms x y)
    have strict : r[U] < r[V] := by
      apply MatrixProbe.strictLoss R[U] a f _ _ ha hf left weak
      obtain ⟨x, hx⟩ := not_forall.mp eq
      obtain ⟨y, hy⟩ := not_forall.mp hx
      have lt : (fiberSum U p x y : ℝ) < (V (p x) y : ℝ) :=
        Nat.cast_lt.mpr (lt_of_le_of_ne (bound x y) hy)
      refine ⟨x, ?_⟩
      rw [← row x]
      exact (pull_row U p b x).trans_lt (Finset.sum_lt_sum
        (fun j _ => terms x j) ⟨y, Finset.mem_univ y, mul_lt_mul_of_pos_right lt (hb y)⟩)
    exact ⟨strict.le, iff_of_false strict.ne eq⟩

/-- A single strict entry in the aggregated row suffices for strict loss. -/
theorem strict_of_leak (U : Matrix I I ℕ) (V : Matrix J J ℕ) (p : I → J)
    (hu : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (U ^ n) i j)
    (hv : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (V ^ n) i j)
    (bound : ∀ x y, fiberSum U p x y ≤ V (p x) y)
    (leak : ∃ x y, fiberSum U p x y < V (p x) y) : r[U] < r[V] := by
  obtain ⟨le, iff⟩ := compare_blocks U V p hu hv bound
  obtain ⟨x, y, h⟩ := leak
  exact lt_of_le_of_ne le (fun e => h.ne (iff.mp e x y))

end Matrices

section Lifts
variable {X : Type u} {E : Type v} {Y : Type w} {F : Type z}
  [Fintype X] [Fintype E] [Fintype Y] [Fintype F]
  [DecidableEq X] [DecidableEq Y]
  {G : Graph X E} {B : Graph Y F}

/-- Principal adjacency on a set, keeping the original multiplicities. -/
abbrev block (G : Graph X E) (C : Set X) : Matrix C C ℕ :=
  G.adj.submatrix Subtype.val Subtype.val

variable (L : G.Lift B) {C : Set X} {D : Set Y}

/-- Projection on selected vertices, using only the above condition. -/
def project (h : LiftReach.Above L C D) (x : C) : D :=
  ⟨L.vertex x.val, h x.val x.property⟩

variable [DecidablePred (· ∈ C)]

/-- Number of named edges omitted from row x over destination y. -/
def lost (C : Set X) [DecidablePred (· ∈ C)] (x : X) (y : Y) : ℕ :=
  ∑ i ∈ (Finset.univ.filter (fun i => L.vertex i = y)).filter (fun i => i ∉ C),
    G.adj x i

/-- Split the full fiber from the lift identity into retained and lost edges. -/
theorem accounting (h : LiftReach.Above L C D) (x : C) (y : D) :
    fiberSum (block G C) (project L h) x y + lost L C x.val y.val =
      block B D (project L h x) y := by
  have keep : fiberSum (block G C) (project L h) x y =
      ∑ i ∈ (Finset.univ.filter (fun i => L.vertex i = y.val)).filter (fun i => i ∈ C),
        G.adj x.val i := by
    unfold fiberSum
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, congrArg Subtype.val (Finset.mem_filter.mp hi).2⟩, i.property⟩
    · intro i _ j _ e
      exact Subtype.ext e
    · intro i hi
      obtain ⟨hf, hc⟩ := Finset.mem_filter.mp hi
      exact ⟨⟨i, hc⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp hf).2⟩, rfl⟩
    · intro _ _
      rfl
  rw [keep, lost, Finset.sum_filter_add_sum_filter_not]
  exact LiftRadius.fiber_entry L x.val y.val

theorem entry_le (h : LiftReach.Above L C D) (x : C) (y : D) :
    fiberSum (block G C) (project L h) x y ≤ block B D (project L h x) y :=
  (Nat.le_add_right _ _).trans (accounting L h x y).le

/-- Equality counts exactly the named edges whose destinations project
into D. Edges projecting outside D have no bearing on this test. -/
theorem entries_iff_closed (h : LiftReach.Above L C D) :
    (∀ x : C, ∀ y : D, fiberSum (block G C) (project L h) x y =
      block B D (project L h x) y) ↔ LiftReach.ClosedOver L C D := by
  constructor
  · intro eq e hs hd
    by_contra out
    let x : C := ⟨G.src e, hs⟩
    let y : D := ⟨L.vertex (G.dst e), hd⟩
    have pos : 0 < G.adj x.val (G.dst e) :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    have missing : 0 < lost L C x.val y.val := by
      unfold lost
      apply lt_of_lt_of_le pos
      exact Finset.single_le_sum (f := fun i => G.adj x.val i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, out⟩)
    have acc := accounting L h x y
    rw [eq x y] at acc
    exact (Nat.lt_add_of_pos_right missing).ne acc.symm
  · intro closed x y
    have miss : lost L C x.val y.val = 0 := by
      unfold lost
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hf, outside⟩ := Finset.mem_filter.mp hi
      have proj : L.vertex i = y.val := (Finset.mem_filter.mp hf).2
      change (Finset.univ.filter (fun e => G.src e = x.val ∧ G.dst e = i)).card = 0
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
      have mem : G.dst e ∈ C := closed e (by rw [hs]; exact x.property)
        (by rw [ht, proj]; exact y.property)
      exact outside (ht ▸ mem)
    simpa only [miss, Nat.add_zero] using accounting L h x y

/-- A noncyclic SCC has no internal edge. Keep its zero-radius case
separate from the positive-length comparison. -/
theorem acyclic_zero (hC : G.isSCC C) (hn : ¬ G.cyclic C) :
    block G C = 0 ∧ spectralRadius ℂ Z[block G C] = 0 := by
  have hz : block G C = 0 := by
    ext x y
    change (Finset.univ.filter (fun e => G.src e = x.val ∧ G.dst e = y.val)).card = 0
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨hs, ht⟩ := (Finset.mem_filter.mp he).2
    have sx : G.src e ∈ C := by rw [hs]; exact x.property
    have ty : G.dst e ∈ C := by rw [ht]; exact y.property
    obtain ⟨n, ⟨p⟩⟩ := PeriodSupport.same_scc G hC ty sx
    exact hn ⟨hC, G.src e, sx, n, ⟨.cons e p⟩⟩
  exact ⟨hz, by rw [hz, map_zero, spectrum.spectralRadius_zero]⟩

variable [DecidablePred (· ∈ D)]

/-- Relative closure is exactly the equality criterion. The statement
works for any nonempty selected sets with the specified power witnesses. -/
theorem restricted [Nonempty C] [Nonempty D] (h : LiftReach.Above L C D)
    (hc : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (block G C ^ n) i j)
    (hd : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (block B D ^ n) i j) :
    r[block G C] ≤ r[block B D] ∧
    (r[block G C] = r[block B D] ↔ LiftReach.ClosedOver L C D) := by
  obtain ⟨le, eq⟩ := compare_blocks (block G C) (block B D) (project L h)
    hc hd (entry_le L h)
  exact ⟨le, eq.trans (entries_iff_closed L h)⟩

/-- SCC interface with the power hypotheses supplied explicitly. -/
theorem scc_comparison (hC : G.isSCC C) (hD : B.isSCC D) (h : LiftReach.Above L C D)
    (hc : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (block G C ^ n) i j)
    (hd : ∀ i j, ∃ n : ℕ, 0 < n ∧ 0 < (block B D ^ n) i j) :
    r[block G C] ≤ r[block B D] ∧
    (r[block G C] = r[block B D] ↔ LiftReach.ClosedOver L C D) := by
  obtain ⟨x, hx⟩ := LiftReach.scc_nonempty hC
  obtain ⟨y, hy⟩ := LiftReach.scc_nonempty hD
  letI : Nonempty C := ⟨⟨x, hx⟩⟩
  letI : Nonempty D := ⟨⟨y, hy⟩⟩
  exact restricted L h hc hd

end Lifts

end P2A.BlockComparison
