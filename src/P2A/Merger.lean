import P2A.Iterate

/-!
First equality of nonwrapping forward projections on the literal scan.
Coordinates within a boundary start at zero. The first site of a line
segment is its left endpoint, so scanning site i moves the cut from i+1 to i.
-/
namespace P2A.Merger
open P2A.Core

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth)

/-- Every site of the shortened word has its entire j-step cone in the input. -/
theorem fits (j : ℕ) (i : Fin (f.span * (t.val - j))) :
    i.val + f.span * j < f.span * t.val := by
  have hi := lt_of_lt_of_eq i.isLt (Nat.mul_sub f.span t.val j)
  omega

/-- Apply j local updates inside the word, retaining just the sites with
complete cones. Truncated length also gives the empty word beyond t. -/
def p (j : ℕ) (s : f.Boundary t) : f.Boundary ⟨t.val - j⟩ :=
  fun i => Iterate.action f j
    (fun k => s ⟨i.val + k.val + 1, by
      have hi := fits f t j i
      have hk : k.val < f.span * j := k.isLt
      omega⟩)
    (s ⟨i.val, by
      have hi := fits f t j i
      omega⟩)

theorem p_zero (s : f.Boundary t) : p f t 0 s = s := rfl

theorem p_zero_iff (s r : f.Boundary t) : p f t 0 s = p f t 0 r ↔ s = r :=
  Iff.rfl

theorem terminal_empty : IsEmpty (Fin (f.span * (t.val - t.val))) := by
  simp only [Nat.sub_self, Nat.mul_zero]
  infer_instance

theorem p_terminal (s r : f.Boundary t) : p f t t.val s = p f t t.val r := by
  funext i
  exact ((terminal_empty f t).false i).elim

/-- A line segment starting at a, with the declared length. -/
def segment (x : Line A) (a : ℤ) : f.Boundary t :=
  fun i => x (a + i.val)

/-- Nonwrapping semantics, valid for every extension and every cut. -/
theorem p_segment (j : ℕ) (x : Line A) (a : ℤ) :
    p f t j (segment f t x a) =
      segment f ⟨t.val - j⟩ (f.lineAt ⟨j⟩ x) a := by
  by_cases hj : j = 0
  · subst j
    rfl
  rw [← Iterate.onLine f ⟨j⟩ (Nat.pos_of_ne_zero hj)]
  funext i
  simp only [p, segment, Rule.onLine, Iterate.rule, Nat.cast_add, Nat.cast_one, add_assoc]

/-- The same scan in left-endpoint coordinates. -/
theorem scan_segment (ht : 0 < t.val) (x : Line A) (a : ℤ) :
    (Iterate.scan f t ht).step (segment f t x (a + 1)) (f.lineAt t x a) =
      segment f t x a := by
  have h : segment f t x (a + 1) = fun i => x (a + i.val + 1) := by
    funext i
    unfold segment
    congr 1
    omega
  rw [h]
  exact Iterate.scan_line f t ht x a

/-- Any boundary and prescribed output occur at site -1 of some line.
Only that site and its right context matter. -/
theorem realize_label (ht : 0 < t.val) (s : f.Boundary t) (y : A) :
    ∃ x : Line A, segment f t x (-1 + 1) = s ∧ f.lineAt t x (-1) = y := by
  let a := (Iterate.rule f t ht).insert s y
  let x : Line A := fun z =>
    if h : 0 ≤ z ∧ z.toNat < f.span * t.val then s ⟨z.toNat, h.2⟩ else a
  have hx (i : Fin (f.span * t.val)) : x (i.val : ℤ) = s i := by
    simp [x, i.isLt]
  refine ⟨x, ?_, ?_⟩
  · funext i
    simpa only [segment, neg_add_cancel, zero_add] using hx i
  · have hctx : (fun i : Fin (Iterate.rule f t ht).span => x (-1 + i.val + 1)) = s := by
      funext i
      rw [show (-1 : ℤ) + i.val + 1 = i.val by omega]
      exact hx i
    have hleft : x (-1) = a := by simp [x]
    rw [← Iterate.onLine f t ht, Rule.onLine, hctx, hleft]
    exact (Iterate.recover f t ht s y a).mp rfl

theorem remaining (j : ℕ) (hj : j ≤ t.val) (x : Line A) :
    f.lineAt ⟨t.val - j⟩ (f.lineAt ⟨j⟩ x) = f.lineAt t x := by
  change f.onLine^[t.val - j] (f.onLine^[j] x) = f.onLine^[t.val] x
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]

/-- The projection intertwines two literal inverse scans with the same label. -/
theorem p_step (ht : 0 < t.val) (j : ℕ) (hj : j < t.val) (s : f.Boundary t) (y : A) :
    p f t j ((Iterate.scan f t ht).step s y) =
      (Iterate.scan f ⟨t.val - j⟩ (Nat.sub_pos_of_lt hj)).step (p f t j s) y := by
  obtain ⟨x, hs, hy⟩ := realize_label f t ht s y
  rw [← hs, ← hy, scan_segment, p_segment, p_segment, ← remaining f t j hj.le x,
    scan_segment]

/-- Equality at the terminal index persists without a scan of depth zero. -/
theorem equal_step (ht : 0 < t.val) (j : ℕ) (hj : j ≤ t.val)
    (s r : f.Boundary t) (y : A) (h : p f t j s = p f t j r) :
    p f t j ((Iterate.scan f t ht).step s y) =
      p f t j ((Iterate.scan f t ht).step r y) := by
  rcases hj.eq_or_lt with he | hl
  · subst j
    exact p_terminal f t _ _
  rw [p_step f t ht j hl, p_step f t ht j hl, h]

/-- Once the projections agree, further shortening preserves that agreement. -/
theorem equal_later (ht : 0 < t.val) {j k : ℕ} (hjk : j ≤ k)
    (s r : f.Boundary t) (h : p f t j s = p f t j r) :
    p f t k s = p f t k r := by
  obtain ⟨a⟩ := (Iterate.scan f t ht).symbols
  obtain ⟨x, hx, -⟩ := realize_label f t ht s a
  obtain ⟨z, hz, -⟩ := realize_label f t ht r a
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [← hx, ← hz, p_segment, p_segment] at h ⊢
  have h' := congrArg (p f ⟨t.val - j⟩ l) h
  rw [p_segment, p_segment] at h'
  have comp (b : Line A) :
      f.lineAt ⟨l⟩ (f.lineAt ⟨j⟩ b) = f.lineAt ⟨j + l⟩ b := by
    change f.onLine^[l] (f.onLine^[j] b) = f.onLine^[j + l] b
    rw [← Function.iterate_add_apply, Nat.add_comm l j]
  rw [show t.val - (j + l) = t.val - j - l by omega]
  simpa only [comp] using h'

open scoped Classical

theorem exists_equal (s r : f.Boundary t) : ∃ j, p f t j s = p f t j r :=
  ⟨t.val, p_terminal f t s r⟩

/-- Total first merger index, including zero for equal inputs. -/
noncomputable def first (s r : f.Boundary t) : ℕ :=
  Nat.find (exists_equal f t s r)

theorem first_eq (s r : f.Boundary t) :
    p f t (first f t s r) s = p f t (first f t s r) r :=
  Nat.find_spec (exists_equal f t s r)

theorem first_min (s r : f.Boundary t) {j : ℕ} (h : p f t j s = p f t j r) :
    first f t s r ≤ j :=
  Nat.find_min' (exists_equal f t s r) h

theorem first_bound (s r : f.Boundary t) : first f t s r ≤ t.val :=
  first_min f t s r (p_terminal f t s r)

theorem first_zero_iff (s r : f.Boundary t) : first f t s r = 0 ↔ s = r := by
  constructor
  · intro h
    have he := first_eq f t s r
    rw [h] at he
    exact (p_zero_iff f t s r).mp he
  · intro h
    exact Nat.eq_zero_of_le_zero (first_min f t s r ((p_zero_iff f t s r).mpr h))

theorem first_step (ht : 0 < t.val) (s r : f.Boundary t) (y : A) :
    first f t ((Iterate.scan f t ht).step s y) ((Iterate.scan f t ht).step r y) ≤
      first f t s r :=
  first_min f t _ _ (equal_step f t ht _ (first_bound f t s r) s r y (first_eq f t s r))

/-- On a literal pair the first index belongs to 1 through t. -/
noncomputable def layer (q : Pair (f.Boundary t)) : Layer t :=
  ⟨first f t q.val.1 q.val.2,
   Nat.pos_of_ne_zero (mt (first_zero_iff f t q.val.1 q.val.2).mp q.property),
   first_bound f t q.val.1 q.val.2⟩

theorem layer_le_iff (ht : 0 < t.val) (q : Pair (f.Boundary t)) (j : ℕ) :
    (layer f t q).val ≤ j ↔ p f t j q.val.1 = p f t j q.val.2 :=
  ⟨fun h => equal_later f t ht h _ _ (first_eq f t _ _), first_min f t _ _⟩

theorem layer_one (q : Pair (f.Boundary ⟨1⟩)) : (layer f ⟨1⟩ q).val = 1 :=
  Nat.le_antisymm (layer f ⟨1⟩ q).le (layer f ⟨1⟩ q).pos

variable (ht : 0 < t.val) [DecidableEq (f.Boundary t)]

/-- Every named edge carries a common label and has an unequal successor. -/
theorem layer_edge (e : (Iterate.scan f t ht).Edge) :
    (layer f t ((Iterate.Q f t ht).dst e)).val ≤
      (layer f t ((Iterate.Q f t ht).src e)).val :=
  first_step f t ht e.val.1.val.1 e.val.1.val.2 e.val.2

theorem layer_walk {q r : Pair (f.Boundary t)} {n : ℕ}
    (w : (Iterate.Q f t ht).Walk q r n) :
    (layer f t r).val ≤ (layer f t q).val := by
  induction w with
  | nil => exact le_rfl
  | cons e _ ih => exact le_trans ih (layer_edge f t ht e)

end P2A.Merger
