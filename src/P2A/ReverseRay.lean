import P2A.TwoSidedLabels

/-! A spatial ray traverses the named scan edges backwards. -/
namespace P2A.ReverseRay

open P2A.Core P2A.TwoSidedLabels

universe u w b c
variable {V : Type u} {E : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (v : ℕ → V) (e : ℕ → E)
  (src : ∀ n, G.src (e n) = v (n+1)) (dst : ∀ n, G.dst (e n) = v n)

include src dst

/-- A single cyclic component contains the vertices and named edges of a tail.
The ray need not be periodic. -/
theorem tail :
    ∃ D : Set V, ∃ N : ℕ, G.cyclic D ∧
      ∀ n ≥ N, v n ∈ D ∧ G.src (e n) ∈ D ∧ G.dst (e n) ∈ D := by
  classical
  have walks (a l : ℕ) : Nonempty (G.Walk (v (a+l)) (v a) l) := by
    induction l with
    | zero => exact ⟨.nil _⟩
    | succ l ih =>
      obtain ⟨p⟩ := ih
      change Nonempty (G.Walk (v ((a+l)+1)) (v a) (l+1))
      rw [← src (a+l)]
      exact ⟨.cons (e (a+l)) (by rw [dst]; exact p)⟩
  have reach (i j : ℕ) (h : i ≤ j) : G.reach (v j) (v i) := by
    have w := walks i (j-i)
    rw [Nat.add_sub_of_le h] at w
    exact ⟨_, w⟩
  have often : ∃ x : V, ∀ a : ℕ, ∃ j ≥ a, v j = x := by
    by_contra bad
    have stop (x : V) : ∃ a : ℕ, ¬ ∃ j ≥ a, v j = x :=
      not_forall.mp (not_exists.mp bad x)
    choose bound hb using stop
    let n := Finset.univ.sup bound
    have hn : bound (v n) ≤ n := Finset.le_sup (f := bound) (Finset.mem_univ _)
    exact hb (v n) ⟨n, hn, rfl⟩
  obtain ⟨x, freq⟩ := often
  obtain ⟨N, _, start⟩ := freq 0
  have inside (n : ℕ) (hn : N ≤ n) : v n ∈ G.component x := by
    obtain ⟨j, hj, ret⟩ := freq n
    exact ⟨ret ▸ reach n j hj, start ▸ reach N n hn⟩
  obtain ⟨j, hj, ret⟩ := freq (N+1)
  have loop := walks N (j-(N+1)+1)
  rw [show N + (j-(N+1)+1) = j by omega, ret, start] at loop
  refine ⟨G.component x, N, ⟨⟨x, rfl⟩, x, ?_, _, loop⟩, ?_⟩
  · exact start ▸ inside N le_rfl
  · intro n hn
    rw [src, dst]
    exact ⟨inside n hn, inside (n+1) (by omega), inside n hn⟩

variable {D : Set V} [DecidablePred (· ∈ D)] {N : ℕ}
  (inside : ∀ n ≥ N, v n ∈ D ∧ G.src (e n) ∈ D ∧ G.dst (e n) ∈ D)

local notation "H" => (Graph.induced G D)

/-- Traversal is from the larger spatial index to the smaller one.
Reading the underlying edge name at j gives edge a + (l-1-j). -/
theorem segment (a : ℕ) (ha : N ≤ a) (l : ℕ) :
    ∃ q : (H).Walk ⟨v (a+l), (inside (a+l) (by omega)).1⟩ ⟨v a, (inside a ha).1⟩ l,
      ∀ j : Fin l, LabelCounts.read H Subtype.val q j = e (a + j.rev.val) := by
  let y : D := ⟨v a, (inside a ha).1⟩
  suffices ∀ x : D, x.val = v (a+l) →
      ∃ q : (H).Walk x y l,
        ∀ j : Fin l, LabelCounts.read H Subtype.val q j = e (a + j.rev.val) from
    this ⟨v (a+l), (inside (a+l) (by omega)).1⟩ rfl
  induction l with
  | zero =>
    intro x hx
    have eq : x = y := Subtype.ext hx
    subst x
    exact ⟨.nil y, fun j => Fin.elim0 j⟩
  | succ l ih =>
    intro x hx
    let b : {z : E // G.src z ∈ D ∧ G.dst z ∈ D} :=
      ⟨e (a+l), (inside (a+l) (by omega)).2⟩
    have eq : (H).src b = x := Subtype.ext ((src (a+l)).trans hx.symm)
    obtain ⟨p, read⟩ := ih ((H).dst b) (dst (a+l))
    subst x
    refine ⟨.cons b p, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      change e (a+l) = e (a + (l+1-(0+1)))
      simp
    | succ j =>
      simp only [LabelCounts.read, Fin.cons_succ]
      rw [read j]
      have eqRev : j.succ.rev.val = j.rev.val := by
        change l + 1 - (j.val + 1 + 1) = l - (j.val + 1)
        omega
      rw [eqRev]

include inside

/-- One internal path realizes all the original edge names at the original
spatial indices, including the case of a block of length zero. -/
theorem spatial_edges (cyc : G.cyclic D) (a : ℕ) (ha : N ≤ a) (l : ℕ) :
    ∃ p : BiPath H, ∀ i : Fin l,
      block (spatial H Subtype.val p) (a : ℤ) l i = e (a + i.val) := by
  classical
  obtain ⟨q, names⟩ := segment G v e src dst inside a ha l
  obtain ⟨p, win⟩ := walk_window G cyc Subtype.val q
  let shift := (a : ℤ) + (l : ℤ) - 1
  refine ⟨⟨fun k => p.val (k+shift), ?_⟩, ?_⟩
  · intro k
    rw [p.property, show k + shift + 1 = k + 1 + shift by omega]
  · intro i
    have w := congrFun win i
    change (p.val (-(1 - (l : ℤ) + i.val))).val =
      LabelCounts.read H Subtype.val q i.rev at w
    change (p.val (-((a : ℤ) + i.val) + shift)).val = e (a + i.val)
    rw [show -((a : ℤ) + i.val) + shift = -(1 - (l : ℤ) + i.val) by
      dsimp [shift]
      omega, w, names i.rev, Fin.rev_rev]

/-- Both labels come from the very same internal path. -/
theorem two_labels {B : Type b} {C : Type c} (left : E → B) (right : E → C)
    (cyc : G.cyclic D) (a : ℕ) (ha : N ≤ a) (l : ℕ) :
    ∃ p : BiPath H, ∀ i : Fin l,
      block (spatial H (fun z => left z.val) p) (a : ℤ) l i = left (e (a + i.val)) ∧
      block (spatial H (fun z => right z.val) p) (a : ℤ) l i = right (e (a + i.val)) := by
  obtain ⟨p, names⟩ := spatial_edges G v e src dst inside cyc a ha l
  exact ⟨p, fun i => ⟨congrArg left (names i), congrArg right (names i)⟩⟩

end P2A.ReverseRay
