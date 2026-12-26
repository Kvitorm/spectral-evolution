import P2A.Merger

/-!
A concrete cascade of inverse scans. Rows are numbered from zero,
starting at the output end. Each step uses the old row contexts.
-/
namespace P2A.Cascade
open P2A.Core

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth)

/-- All stacks, with no compatibility condition between rows. -/
abbrev Stack := Fin t.val → Fin f.span → A

/-- The letter after the first i inversions. At zero this is the input label. -/
def feed (s : Stack f t) (y : A) : (i : ℕ) → i ≤ t.val → A
  | 0, _ => y
  | i + 1, h => f.insert (s ⟨i, h⟩) (feed s y i (Nat.le_of_succ_le h))

theorem feed_zero (s : Stack f t) (y : A) : feed f t s y 0 (Nat.zero_le _) = y := rfl

theorem feed_succ (s : Stack f t) (y : A) (i : Fin t.val) :
    feed f t s y (i.val + 1) i.isLt =
      f.insert (s i) (feed f t s y i.val i.isLt.le) := rfl

/-- The last inserted letter at positive depth. -/
def bottom (s : Stack f t) (y : A) : A := feed f t s y t.val le_rfl

/-- Each row uses the original one-step inverse scan with its own incoming label. -/
def machine : Machine (Stack f t) A where
  states := by
    obtain ⟨s⟩ := f.inverseScan.states
    exact ⟨fun _ => s⟩
  symbols := f.inverseScan.symbols
  step s y i := f.inverseScan.step (s i) (feed f t s y i.val i.isLt.le)

theorem step_row (s : Stack f t) (y : A) (i : Fin t.val) :
    (machine f t).step s y i =
      f.inverseScan.step (s i) (feed f t s y i.val i.isLt.le) := rfl

/-- Row i contains the first w letters of the projection at time t−(i+1). -/
def R (s : f.Boundary t) : Stack f t :=
  fun i k => Merger.p f t (t.val - (i.val + 1)) s ⟨k.val, by
    change k.val < f.span * (t.val - (t.val - (i.val + 1)))
    have hi := i.isLt
    have h : 1 ≤ t.val - (t.val - (i.val + 1)) := by omega
    exact lt_of_lt_of_le k.isLt (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left f.span h)⟩

/-- A one-step context starting at a. -/
def row (x : Line A) (a : ℤ) : Fin f.span → A := fun k => x (a + k.val)

theorem R_segment (x : Line A) (a : ℤ) (i : Fin t.val) :
    R f t (Merger.segment f t x a) i =
      row f (f.lineAt ⟨t.val - (i.val + 1)⟩ x) a := by
  funext k
  unfold R
  rw [Merger.p_segment]
  rfl

theorem insert_row (x : Line A) (a : ℤ) :
    f.insert (row f x (a + 1)) (f.onLine x a) = x a := by
  have e : row f x (a + 1) = fun k => x (a + k.val + 1) := by
    funext k
    unfold row
    congr 1
    omega
  rw [e]
  exact Equiv.symm_apply_apply _ _

theorem scan_row (x : Line A) (a : ℤ) :
    f.inverseScan.step (row f x (a + 1)) (f.onLine x a) = row f x a := by
  funext k
  simp only [Rule.inverseScan]
  split
  · rename_i h
    rw [insert_row]
    simp only [row, h, Nat.cast_zero, add_zero]
  · simp only [row]
    congr 1
    omega

theorem peel (x : Line A) (i : ℕ) (hi : i < t.val) :
    f.lineAt ⟨t.val - i⟩ x = f.onLine (f.lineAt ⟨t.val - (i + 1)⟩ x) := by
  change f.onLine^[t.val - i] x = f.onLine (f.onLine^[t.val - (i + 1)] x)
  rw [show t.val - i = (t.val - (i + 1)) + 1 by omega, Function.iterate_succ_apply']

/-- After i rows the next label is the letter at site a at time t−i. -/
theorem feed_segment (x : Line A) (a : ℤ) (i : ℕ) (hi : i ≤ t.val) :
    feed f t (R f t (Merger.segment f t x (a + 1))) (f.lineAt t x a) i hi =
      f.lineAt ⟨t.val - i⟩ x a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [feed, ih, R_segment, peel f t x i hi]
    exact insert_row f _ a

variable (ht : 0 < t.val)

/-- Each common input symbol advances the projected state by one cascade step. -/
theorem R_step (s : f.Boundary t) (y : A) :
    R f t ((Iterate.scan f t ht).step s y) = (machine f t).step (R f t s) y := by
  obtain ⟨x, hs, hy⟩ := Merger.realize_label f t ht s y
  rw [← hs, ← hy, Merger.scan_segment]
  funext i
  rw [step_row, R_segment, R_segment, feed_segment, peel f t x i.val i.isLt]
  exact (scan_row f _ _).symm

/-- The bottom insertion agrees with the inverse of the literal t-step table. -/
theorem bottom_insert (s : f.Boundary t) (y : A) :
    bottom f t (R f t s) y = (Iterate.rule f t ht).insert s y := by
  obtain ⟨x, hs, hy⟩ := Merger.realize_label f t ht s y
  rw [← hs, ← hy, bottom, feed_segment, Nat.sub_self]
  have e := congrFun (Merger.scan_segment f t ht x (-1)) ⟨0, Nat.mul_pos f.positive ht⟩
  change (Iterate.rule f t ht).insert (Merger.segment f t x (-1 + 1)) (f.lineAt t x (-1)) =
    x (-1 + ((0 : ℕ) : ℤ)) at e
  simpa only [Nat.cast_zero, add_zero] using e.symm

theorem bottom_head (s : f.Boundary t) (y : A) :
    bottom f t (R f t s) y =
      (Iterate.scan f t ht).step s y ⟨0, Nat.mul_pos f.positive ht⟩ :=
  bottom_insert f t ht s y

theorem R_foldl (s : f.Boundary t) (ys : List A) :
    R f t (ys.foldl (Iterate.scan f t ht).step s) =
      ys.foldl (machine f t).step (R f t s) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, List.foldl_cons, ih, R_step]

/-- Arbitrary words are processed in Core.Machine.run order. -/
theorem R_run {k : ScanLength} (s : f.Boundary t) (ys : Word A k) :
    R f t ((Iterate.scan f t ht).run s ys) = (machine f t).run (R f t s) ys :=
  R_foldl f t ht s (List.ofFn ys)

/-- Candidate reconstruction for the later overwrite argument. Output coordinate
k records the insertion after the prefix of length wt−1−k, newest first. -/
def reconstruct (s : Stack f t) (ys : Word A ⟨f.span * t.val⟩) : f.Boundary t :=
  fun k =>
    let i : Fin (f.span * t.val) := ⟨f.span * t.val - 1 - k.val, by
      have hk := k.isLt
      omega⟩
    bottom f t (((List.ofFn ys).take i.val).foldl (machine f t).step s) (ys i)

end P2A.Cascade
