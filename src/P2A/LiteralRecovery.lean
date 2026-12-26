import P2A.Cascade

/-!
Recover the literal state from the projected start and a full word.
Each insertion survives at the coordinate equal to the number of later
symbols, provided that coordinate is still inside the declared boundary.
-/
namespace P2A.LiteralRecovery
open P2A.Core

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- A pre-existing coordinate survives a list of shifts whenever the
translated coordinate is in range. -/
theorem shifted (s : f.Boundary t) (zs : List A) (k j : Fin (f.span * t.val))
    (hk : k.val = j.val + zs.length) :
    zs.foldl (Iterate.scan f t ht).step s k = s j := by
  induction zs generalizing s j with
  | nil => exact congrArg s (Fin.ext hk)
  | cons y zs ih =>
    rw [List.length_cons] at hk
    have hj : j.val + 1 < f.span * t.val := by omega
    let next : Fin (f.span * t.val) := ⟨j.val + 1, hj⟩
    have he : k.val = next.val + zs.length := by
      change k.val = j.val + 1 + zs.length
      omega
    rw [List.foldl_cons, ih _ next he, Iterate.update]
    simp [next]

/-- The bottom insertion at y is still visible after any suffix shorter
than the boundary. Its incoming stack is taken before consuming y. -/
theorem insertion (s : f.Boundary t) (pre : List A) (y : A) (post : List A)
    (k : Fin (f.span * t.val)) (hk : k.val = post.length) :
    (pre ++ y :: post).foldl (Iterate.scan f t ht).step s k =
      Cascade.bottom f t (pre.foldl (Cascade.machine f t).step (Cascade.R f t s)) y := by
  rw [List.foldl_append, List.foldl_cons]
  rw [shifted f t ht _ post k ⟨0, Nat.mul_pos f.positive ht⟩ (by
    change k.val = 0 + post.length
    exact hk.trans (Nat.zero_add _).symm)]
  rw [← Cascade.R_foldl f t ht]
  exact (Cascade.bottom_insert f t ht _ _).symm

/-- For any word, read a surviving insertion by its processing index i.
There are exactly k subsequent letters. -/
theorem run_at {n : ScanLength} (s : f.Boundary t) (ys : Word A n)
    (i : Fin n.val) (k : Fin (f.span * t.val)) (h : i.val + 1 + k.val = n.val) :
    (Iterate.scan f t ht).run s ys k =
      Cascade.bottom f t
        (((List.ofFn ys).take i.val).foldl (Cascade.machine f t).step (Cascade.R f t s))
        (ys i) := by
  have hi : i.val < (List.ofFn ys).length := by
    rw [List.length_ofFn]
    exact i.isLt
  have splitWord : List.ofFn ys =
      (List.ofFn ys).take i.val ++ ys i :: (List.ofFn ys).drop (i.val + 1) := by
    have e := (List.take_append_drop i.val (List.ofFn ys)).symm
    rw [List.drop_eq_getElem_cons hi, List.getElem_ofFn] at e
    exact e
  conv_lhs =>
    rw [Machine.run, splitWord]
  apply insertion
  rw [List.length_drop, List.length_ofFn]
  omega

/-- Full literal overwrite, in the orientation of DelayOperator's hm. -/
theorem hm (s : f.Boundary t) (ys : Word A ⟨f.span * t.val⟩) :
    (Iterate.scan f t ht).run s ys =
      Cascade.reconstruct f t (Cascade.R f t s) ys := by
  funext k
  let i : Fin (f.span * t.val) := ⟨f.span * t.val - 1 - k.val, by
    have hk := k.isLt
    omega⟩
  have hi : i.val + 1 + k.val = f.span * t.val := by
    change f.span * t.val - 1 - k.val + 1 + k.val = f.span * t.val
    omega
  exact run_at f t ht s ys i k hi

/-- After an arbitrary prefix, the final full block suffices when its
starting stack is obtained by advancing the original projection. -/
theorem suffix (s : f.Boundary t) (pre : List A) (ys : Word A ⟨f.span * t.val⟩) :
    (pre ++ List.ofFn ys).foldl (Iterate.scan f t ht).step s =
      Cascade.reconstruct f t
        (pre.foldl (Cascade.machine f t).step (Cascade.R f t s)) ys := by
  rw [List.foldl_append, ← Cascade.R_foldl f t ht]
  exact hm f t ht _ ys

end P2A.LiteralRecovery
