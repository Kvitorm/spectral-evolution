import P2A.InputLabels

/-! A full-line collision gives an ordered-pair ray. Spatial indices increase
along the enumeration, while every edge points back one index. -/
namespace P2A.CollisionRay
open P2A.Core

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- The whole declared right context at i, starting at site i+1. -/
def ctx (x : Line A) (i : ℤ) : f.Boundary t :=
  fun j => x (i + j.val + 1)

theorem step_ctx (x : Line A) (i : ℤ) :
    (Iterate.scan f t ht).step (ctx f t x (i+1)) (f.lineAt t x (i+1)) =
      ctx f t x i := by
  unfold ctx
  rw [Iterate.scan_line]
  funext j
  congr 1
  omega

variable (x y : Line A) (h : f.lineAt t x = f.lineAt t y) (m : ℤ) (hm : x m ≠ y m)

include ht h hm in
theorem right_ne (i : ℤ) (hi : m ≤ i) : ctx f t x i ≠ ctx f t y i := by
  have base : ctx f t x m ≠ ctx f t y m := by
    intro he
    have out := congrFun h m
    rw [← Iterate.onLine f t ht] at out
    change (Iterate.rule f t ht).perm (ctx f t x m) (x m) =
      (Iterate.rule f t ht).perm (ctx f t y m) (y m) at out
    rw [he] at out
    exact hm (((Iterate.rule f t ht).perm _).injective out)
  have aux (n : ℕ) : ctx f t x (m+n) ≠ ctx f t y (m+n) := by
    induction n with
    | zero => simpa using base
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      intro he
      apply ih
      rw [← step_ctx f t ht x (m+n), ← step_ctx f t ht y (m+n), he, h]
  have hn := aux (i-m).toNat
  rwa [show m + ((i-m).toNat : ℤ) = i by omega] at hn

/-- Vertex zero is at the chosen disagreement. -/
def vertex (n : ℕ) : Pair (f.Boundary t) :=
  ⟨(ctx f t x (m+n), ctx f t y (m+n)), right_ne f t ht x y h m hm _ (by omega)⟩

local notation "V" => vertex f t ht x y h m hm

/-- The retained name uses the output at the source site. -/
def edge (n : ℕ) : (Iterate.scan f t ht).Edge :=
  ⟨(V (n+1), f.lineAt t x (m+n+1)), by
    change (Iterate.scan f t ht).step (ctx f t x (m+↑(n+1))) (f.lineAt t x (m+n+1)) ≠
      (Iterate.scan f t ht).step (ctx f t y (m+↑(n+1))) (f.lineAt t x (m+n+1))
    rw [Nat.cast_succ, ← add_assoc, step_ctx, h, step_ctx]
    exact (V n).property⟩

local notation "E" => edge f t ht x y h m hm

variable [dec : DecidableEq (f.Boundary t)]

theorem endpoints (n : ℕ) :
    (Iterate.Q f t ht).src (E n) = V (n+1) ∧
    (Iterate.Q f t ht).dst (E n) = V n := by
  refine ⟨rfl, Subtype.ext ?_⟩
  rw [(Iterate.ordered f t ht (E n)).2]
  change ((Iterate.scan f t ht).step (ctx f t x (m+↑(n+1))) (f.lineAt t x (m+n+1)),
    (Iterate.scan f t ht).step (ctx f t y (m+↑(n+1))) (f.lineAt t x (m+n+1))) =
    (ctx f t x (m+n), ctx f t y (m+n))
  rw [Nat.cast_succ, ← add_assoc, step_ctx, h, step_ctx]

omit dec in
theorem output (n : ℕ) :
    (Iterate.scan f t ht).label (E n) = f.lineAt t x (m+n+1) ∧
    (Iterate.scan f t ht).label (E n) = f.lineAt t y (m+n+1) :=
  ⟨rfl, congrFun h _⟩

/-- The second track uses the same edge symbol with its own boundary. -/
def partner (e : (Iterate.scan f t ht).Edge) : A :=
  (Iterate.rule f t ht).insert e.val.1.val.2 e.val.2

include dec in
theorem inputs (n : ℕ) :
    InputLabels.input f t ht (E n) = x (m+n+1) ∧
    partner f t ht (E n) = y (m+n+1) := by
  let j : Fin (f.span * t.val) := ⟨0, Nat.mul_pos f.positive ht⟩
  change ((Iterate.Q f t ht).dst (E n)).val.1 j = _ ∧
    ((Iterate.Q f t ht).dst (E n)).val.2 j = _
  rw [(endpoints f t ht x y h m hm n).2]
  simp [vertex, ctx, j]

include h in
/-- One choice of origin, vertices and edges realizes all three tracks.
There is no requirement on a transition past the initial vertex. -/
theorem exists_ray (hne : x ≠ y) :
    ∃ (a : ℤ) (v : ℕ → Pair (f.Boundary t)) (e : ℕ → (Iterate.scan f t ht).Edge),
      x a ≠ y a ∧ ∀ n : ℕ,
      (v n).val = (ctx f t x (a+n), ctx f t y (a+n)) ∧
      (Iterate.Q f t ht).src (e n) = v (n+1) ∧
      (Iterate.Q f t ht).dst (e n) = v n ∧
      (Iterate.scan f t ht).label (e n) = f.lineAt t x (a+n+1) ∧
      (Iterate.scan f t ht).label (e n) = f.lineAt t y (a+n+1) ∧
      InputLabels.input f t ht (e n) = x (a+n+1) ∧
      partner f t ht (e n) = y (a+n+1) := by
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := by
    by_contra! he
    exact hne (funext he)
  refine ⟨a, vertex f t ht x y h a ha, edge f t ht x y h a ha, ha, fun n => ?_⟩
  have ep := endpoints f t ht x y h a ha n
  have lab := output f t ht x y h a ha n
  exact ⟨rfl, ep.1, ep.2, lab.1, lab.2, inputs f t ht x y h a ha n⟩

end P2A.CollisionRay
