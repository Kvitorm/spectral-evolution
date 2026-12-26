import P2A.Cascade

/-! Recovery of an arbitrary inverse stack from the last wt bottom insertions. -/
namespace P2A.StackRecovery
open P2A.Core

universe v
variable {A : Type v} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
  (u : Cascade.Stack f t) (ys : Word A ⟨f.span * t.val⟩)

/-- State after consuming the first m labels. -/
def state (m : ℕ) : Cascade.Stack f t :=
  ((List.ofFn ys).take m).foldl (Cascade.machine f t).step u

theorem state_step (a : ℕ) (ha : a < f.span * t.val) :
    state f t u ys (a+1) =
      (Cascade.machine f t).step (state f t u ys a) (ys ⟨a, ha⟩) := by
  have h : a < (List.ofFn ys).length := by simpa only [List.length_ofFn] using ha
  simp only [state, List.take_succ_eq_append_getElem h, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getElem_ofFn]

theorem state_end : state f t u ys (f.span * t.val) = (Cascade.machine f t).run u ys := by
  have h : (List.ofFn ys).take (f.span * t.val) = List.ofFn ys := by
    simpa only [List.length_ofFn] using (List.take_length (l := List.ofFn ys))
  unfold state Machine.run
  rw [h]

/-- Wire r after the first r inversions, at chronological step a (starting at zero). -/
def wire (a : Fin (f.span * t.val)) (r : ℕ) (hr : r ≤ t.val) : A :=
  Cascade.feed f t (state f t u ys a.val) (ys a) r hr

/-- After k later shifts an inserted letter is at coordinate k. No condition on u. -/
theorem row_suffix (i : Fin t.val) (a : Fin (f.span * t.val))
    (k : ℕ) (hk : k < f.span) (h : a.val + k < f.span * t.val) :
    state f t u ys (a.val + k + 1) i ⟨k, hk⟩ = wire f t u ys a (i.val+1) i.isLt := by
  induction k with
  | zero =>
    rw [state_step f t u ys (a.val + 0) h]
    rfl
  | succ k ih =>
    rw [state_step f t u ys (a.val + (k+1)) h]
    change state f t u ys (a.val + k + 1) i ⟨k, by omega⟩ = _
    exact ih (by omega) (by omega)

/-- Position k in a wire history counts back from the final insertion. -/
def recent (r : ℕ) (hr : r ≤ t.val) (k : ℕ) (hk : k < f.span * t.val) : A :=
  wire f t u ys ⟨f.span * t.val - 1 - k, by omega⟩ r hr

theorem recent_congr {r s k l : ℕ} {hr : r ≤ t.val} {hs : s ≤ t.val}
    {hk : k < f.span * t.val} {hl : l < f.span * t.val} (e : r = s) (e' : k = l) :
    recent f t u ys r hr k hk = recent f t u ys s hs l hl := by
  subst s
  subst l
  rfl

theorem row_at (i : Fin t.val) (m : ℕ) (hm : m ≤ f.span * t.val)
    (k : Fin f.span) (hk : k.val < m) :
    state f t u ys m i k =
      recent f t u ys (i.val+1) i.isLt (f.span * t.val - m + k.val) (by omega) := by
  unfold recent
  let a : Fin (f.span * t.val) :=
    ⟨f.span * t.val - 1 - (f.span * t.val - m + k.val), by omega⟩
  have e : a.val + k.val + 1 = m := by dsimp [a]; omega
  have q := row_suffix f t u ys i a k.val k.isLt (by omega)
  rw [e] at q
  exact q

/-- One forward update on the complete part of a history recovers the incoming wire.
The context is the row immediately before that insertion. -/
theorem recent_step (i : Fin t.val) (k : ℕ) (hk : k + f.span < f.span * t.val) :
    f.perm (fun b => recent f t u ys (i.val+1) i.isLt (k + b.val + 1) (by omega))
      (recent f t u ys (i.val+1) i.isLt k (by omega)) =
        recent f t u ys i.val i.isLt.le k (by omega) := by
  let a := f.span * t.val - 1 - k
  have ha : f.span ≤ a := by dsimp [a]; omega
  have hlt : a < f.span * t.val := by dsimp [a]; omega
  have ctx : (fun b : Fin f.span =>
      recent f t u ys (i.val+1) i.isLt (k + b.val + 1) (by omega)) =
      state f t u ys a i := by
    funext b
    have h := row_at f t u ys i a hlt.le b (b.isLt.trans_le ha)
    have e : f.span * t.val - a + b.val = k + b.val + 1 := by dsimp [a]; omega
    exact (recent_congr f t u ys rfl e.symm).trans h.symm
  rw [ctx]
  exact (f.perm (state f t u ys a i)).apply_symm_apply _

/-- Each forward step recovers one higher wire and shortens the usable suffix by w.
Any line extending the bottom history works. -/
theorem recover_line (x : Line A) (hx : Merger.segment f t x 0 = Cascade.reconstruct f t u ys)
    (j : ℕ) (hj : j ≤ t.val) (k : ℕ) (hk : k + f.span * j < f.span * t.val) :
    f.lineAt ⟨j⟩ x (k : ℤ) =
      recent f t u ys (t.val - j) (Nat.sub_le _ _) k (by omega) := by
  induction j generalizing k with
  | zero =>
    have h := congrFun hx (⟨k, by omega⟩ : Fin (f.span * t.val))
    simp only [Merger.segment, zero_add] at h
    exact h
  | succ j ih =>
    rw [Nat.mul_succ] at hk
    let i : Fin t.val := ⟨t.val - (j+1), by omega⟩
    have e : t.val - j = i.val + 1 := by dsimp [i]; omega
    have prev (l : ℕ) (hl : l + f.span * j < f.span * t.val) :
        f.lineAt ⟨j⟩ x (l : ℤ) = recent f t u ys (i.val+1) i.isLt l (by omega) :=
      (ih (by omega) l hl).trans (recent_congr f t u ys e rfl)
    have ctx : (fun b : Fin f.span => f.lineAt ⟨j⟩ x ((k : ℤ) + b.val + 1)) =
        (fun b => recent f t u ys (i.val+1) i.isLt (k + b.val + 1) (by omega)) := by
      funext b
      simpa only [Nat.cast_add, Nat.cast_one] using prev (k + b.val + 1) (by omega)
    change f.onLine^[j+1] x (k : ℤ) = _
    rw [Function.iterate_succ_apply']
    change f.perm (fun b => f.lineAt ⟨j⟩ x ((k : ℤ) + b.val + 1))
      (f.lineAt ⟨j⟩ x (k : ℤ)) = _
    rw [ctx, prev k (by omega)]
    exact recent_step f t u ys i k (by omega)

include ht in
/-- All entries of p_j are the newest d−wj letters on wire t−j. -/
theorem projection (j : ℕ) (hj : j ≤ t.val) (k : Fin (f.span * (t.val - j))) :
    Merger.p f t j (Cascade.reconstruct f t u ys) k =
      recent f t u ys (t.val-j) (Nat.sub_le _ _) k.val
        (by have := Merger.fits f t j k; omega) := by
  obtain ⟨x, hx, _⟩ := Merger.realize_label f t ht (Cascade.reconstruct f t u ys)
    (ys ⟨0, Nat.mul_pos f.positive ht⟩)
  rw [neg_add_cancel] at hx
  rw [← hx, Merger.p_segment]
  simp only [Merger.segment, zero_add]
  exact recover_line f t u ys x hx j hj k.val (Merger.fits f t j k)

include ht in
/-- The stack overwrite, with no restriction on the starting state. -/
theorem hk :
    (Cascade.machine f t).run u ys = Cascade.R f t (Cascade.reconstruct f t u ys) := by
  funext i k
  have hspan : f.span ≤ f.span * t.val := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left f.span ht
  have h := row_at f t u ys i (f.span * t.val) le_rfl k (k.isLt.trans_le hspan)
  rw [state_end] at h
  unfold Cascade.R
  rw [projection f t ht u ys _ (Nat.sub_le _ _)]
  exact h.trans (recent_congr f t u ys (by omega) (by simp))

end P2A.StackRecovery
