import P2A.ReverseRay
import P2A.CollisionRay
import P2A.Collar

/-! Synchronized spatial blocks on a single cyclic tail of a collision. -/
namespace P2A.SpatialTailBlocks

open P2A.Core P2A.TwoSidedLabels
open scoped Classical

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
  [DecidableEq (f.Boundary t)] (x y : Line A)

local notation "Qscan" => (Iterate.Q f t ht)
local notation "ScanEdge" => (Machine.Edge (Iterate.scan f t ht))
local notation "outputL" => (Machine.label (Iterate.scan f t ht))
local notation "inputL" => (InputLabels.input f t ht)
local notation "secondL" => (CollisionRay.partner f t ht)

/-- Edge k reads site k and runs from the next vertex to the current one.
Nothing is required of the two functions to the left of the cutoff. -/
def Tail (D : Set (Pair (f.Boundary t))) (b : ℤ) (e : ℤ → ScanEdge) : Prop :=
  (Qscan).cyclic D ∧ ∃ v : ℤ → Pair (f.Boundary t), ∀ k : ℤ, b ≤ k →
    (Qscan).src (e k) = v (k+1) ∧ (Qscan).dst (e k) = v k ∧
    (Qscan).src (e k) ∈ D ∧ (Qscan).dst (e k) ∈ D ∧
    outputL (e k) = f.lineAt t x k ∧ outputL (e k) = f.lineAt t y k ∧
    inputL (e k) = x k ∧ secondL (e k) = y k

theorem exists_tail (eq : f.lineAt t x = f.lineAt t y) (ne : x ≠ y) :
    ∃ D b e, Tail f t ht x y D b e := by
  obtain ⟨a, v, e, _, ray⟩ := CollisionRay.exists_ray f t ht x y eq ne
  obtain ⟨D, N, cyc, inside⟩ := ReverseRay.tail Qscan v e
    (fun n => (ray n).2.1) (fun n => (ray n).2.2.1)
  let idx := fun k : ℤ => (k - (a+1)).toNat
  refine ⟨D, a+N+1, fun k => e (idx k), cyc, fun k => v (idx k), ?_⟩
  intro k hk
  have bound : N ≤ idx k := by unfold idx; omega
  have nxt : idx (k+1) = idx k + 1 := by unfold idx; omega
  have site : a + (idx k : ℤ) + 1 = k := by unfold idx; omega
  obtain ⟨_, src, dst, labs⟩ := ray (idx k)
  rw [site] at labs
  exact ⟨src.trans (congrArg v nxt.symm), dst, (inside _ bound).2.1,
    (inside _ bound).2.2, labs⟩

variable {D : Set (Pair (f.Boundary t))} {b : ℤ} {e : ℤ → (Iterate.scan f t ht).Edge}
  (h : Tail f t ht x y D b e)
local notation "Inner" => (Graph.induced Qscan D)
local notation "outTag" => (fun z => outputL (Subtype.val z))
local notation "inTag" => (fun z => inputL (Subtype.val z))
local notation "otherTag" => (fun z => secondL (Subtype.val z))

include h

/-- Rebase the restricted ray at s, then move the two-sided witness
back to the signed spatial coordinates. This also covers length zero. -/
theorem named_block (s : ℤ) (hs : b ≤ s) (l : ℕ) :
    ∃ p : BiPath Inner, ∀ i : Fin l,
      block (spatial Inner Subtype.val p) s l i = e (s + i.val) := by
  obtain ⟨cyc, v, tail⟩ := h
  let V := fun n : ℕ => v (s+n)
  let E := fun n : ℕ => e (s+n)
  have src : ∀ n, (Qscan).src (E n) = V (n+1) := by
    intro n
    change (Qscan).src (e (s+n)) = v (s + ((n+1 : ℕ) : ℤ))
    rw [show s + ((n+1 : ℕ) : ℤ) = s + n + 1 by omega]
    exact (tail (s+n) (by omega)).1
  have dst : ∀ n, (Qscan).dst (E n) = V n := fun n => (tail (s+n) (by omega)).2.1
  have inside : ∀ n ≥ 0, V n ∈ D ∧ (Qscan).src (E n) ∈ D ∧ (Qscan).dst (E n) ∈ D := by
    intro n _
    obtain ⟨_, _, a, c, _⟩ := tail (s+n) (by omega)
    exact ⟨(dst n) ▸ (show (Qscan).dst (E n) ∈ D from c), a, c⟩
  obtain ⟨q, names⟩ := ReverseRay.spatial_edges Qscan V E src dst inside cyc 0 le_rfl l
  refine ⟨⟨fun k => q.val (k+s), ?_⟩, ?_⟩
  · intro k
    rw [q.property, show k+s+1 = k+1+s by omega]
  · intro i
    change (q.val (-(s+i.val)+s)).val = e (s+i.val)
    have name := names i
    change (q.val (-((0 : ℤ)+i.val))).val = E (0 + i.val) at name
    rw [zero_add, Nat.zero_add] at name
    rw [show -(s+i.val)+s = -(i.val : ℤ) by omega]
    exact name

/-- The two labels and the edge names have one common witness. -/
theorem pair_block (s : ℤ) (hs : b ≤ s) (l : ℕ) :
    ∃ p : BiPath Inner,
      (∀ i : Fin l, block (spatial Inner Subtype.val p) s l i = e (s+i.val)) ∧
      block (spatial Inner outTag p) s l = block (f.lineAt t x) s l ∧
      block (spatial Inner inTag p) s l = block x s l := by
  obtain ⟨p, names⟩ := named_block f t ht x y h s hs l
  obtain ⟨_, _, tail⟩ := h
  refine ⟨p, names, ?_, ?_⟩
  · funext i
    obtain ⟨_, _, _, _, lab, _⟩ := tail (s+i.val) (by omega)
    exact (congrArg outputL (names i)).trans lab
  · funext i
    obtain ⟨_, _, _, _, _, _, lab, _⟩ := tail (s+i.val) (by omega)
    exact (congrArg inputL (names i)).trans lab

/-- Keep the same edge witness while adding the second inserted letter. -/
theorem triple_block (s : ℤ) (hs : b ≤ s) (l : ℕ) :
    ∃ p : BiPath Inner,
      (∀ i : Fin l, block (spatial Inner Subtype.val p) s l i = e (s+i.val)) ∧
      block (spatial Inner outTag p) s l = block (f.lineAt t x) s l ∧
      block (spatial Inner inTag p) s l = block x s l ∧
      block (spatial Inner otherTag p) s l = block y s l := by
  obtain ⟨p, names, out, inp⟩ := pair_block f t ht x y h s hs l
  obtain ⟨_, _, tail⟩ := h
  refine ⟨p, names, out, inp, ?_⟩
  funext i
  obtain ⟨_, _, _, _, _, _, _, lab⟩ := tail (s+i.val) (by omega)
  exact (congrArg secondL (names i)).trans lab

/-- All three words belong to their respective presented languages. -/
theorem languages (s : ℤ) (hs : b ≤ s) (l : ℕ) :
    Collar.readBlock l (f.lineAt t x) s ∈ Collar.language l (presented Inner outTag) ∧
    Collar.readBlock l x s ∈ Collar.language l (presented Inner inTag) ∧
    Collar.readBlock l y s ∈ Collar.language l (presented Inner otherTag) := by
  obtain ⟨p, _, out, inp, partner⟩ := triple_block f t ht x y h s hs l
  exact ⟨⟨_, ⟨p, rfl⟩, s, out⟩, ⟨_, ⟨p, rfl⟩, s, inp⟩, ⟨_, ⟨p, rfl⟩, s, partner⟩⟩

omit h in
/-- One component, cutoff and named edge function for the entire right tail.
Only the extending path may depend on the requested segment. -/
theorem joint (eq : f.lineAt t x = f.lineAt t y) (ne : x ≠ y) :
    ∃ C a E, Tail f t ht x y C a E ∧
      ∀ s : ℤ, a ≤ s → ∀ l : ℕ,
      let J := Graph.induced Qscan C
      (∃ p : BiPath J,
        (∀ i : Fin l, block (spatial J Subtype.val p) s l i = E (s+i.val)) ∧
        block (spatial J outTag p) s l = block (f.lineAt t x) s l ∧
        block (spatial J inTag p) s l = block x s l ∧
        block (spatial J otherTag p) s l = block y s l) ∧
      Collar.readBlock l (f.lineAt t x) s ∈ Collar.language l (presented J outTag) ∧
      Collar.readBlock l x s ∈ Collar.language l (presented J inTag) ∧
      Collar.readBlock l y s ∈ Collar.language l (presented J otherTag) := by
  obtain ⟨C, a, E, ht'⟩ := exists_tail f t ht x y eq ne
  exact ⟨C, a, E, ht', fun s hs l =>
    ⟨triple_block f t ht x y ht' s hs l, languages f t ht x y ht' s hs l⟩⟩

end P2A.SpatialTailBlocks
