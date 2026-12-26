import P2A.RingBoundary
import P2A.Merger

/-!
First merger on indexed periodic configurations.
A cut is an ordered sample, with every repeated offset retained.
Inside a common fiber, equality at the marked cut detects global equality.
-/
namespace P2A.RingMerger
open P2A.Core P2A.RingBoundary

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth)
  (ht : 0 < t.val) (n : Width)

/-- Every retained coordinate is the corresponding periodic sample of the
j-step image. This holds at every cut, even if the window winds many times. -/
theorem p_cut (x : RingConfig A n) (i j : ℕ) :
    Merger.p f t j (cut f t n x i) =
      cut f ⟨t.val - j⟩ n (f.ringAt n ⟨j⟩ x) i := by
  by_cases hj : j = 0
  · subst j
    rfl
  rw [← Iterate.onRing f ⟨j⟩ (Nat.pos_of_ne_zero hj) n]
  funext k
  simp only [Merger.p, cut, Rule.onRing, Iterate.rule, Nat.add_assoc, Nat.mod_add_mod]

/-- The last t−j steps of the j-step image give the t-step image. -/
theorem remaining (x : RingConfig A n) (j : ℕ) (hj : j ≤ t.val) :
    f.ringAt n ⟨t.val - j⟩ (f.ringAt n ⟨j⟩ x) = f.ringAt n t x := by
  change (f.onRing n)^[t.val - j] ((f.onRing n)^[j] x) = (f.onRing n)^[t.val] x
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]

include ht in
/-- A full cut together with a fixed positive-depth output determines its input. -/
theorem cut_eq_iff (x z : RingConfig A n) (h : f.ringAt n t x = f.ringAt n t z) :
    cut f t n x 0 = cut f t n z 0 ↔ x = z := by
  constructor
  · intro he
    exact (decode_cut f t ht n x _ h).symm.trans
      ((congrArg (decode f t ht n (f.ringAt n t z)) he).trans
        (decode_cut f t ht n z _ rfl))
  · rintro rfl
    rfl

include ht in
/-- With a common final image, one projected cut detects equality on the
whole indexed ring. The terminal case does not use a depth-zero decoder. -/
theorem p_cut_iff (x z : RingConfig A n) (h : f.ringAt n t x = f.ringAt n t z)
    (j : ℕ) (hj : j ≤ t.val) :
    Merger.p f t j (cut f t n x 0) = Merger.p f t j (cut f t n z 0) ↔
      f.ringAt n ⟨j⟩ x = f.ringAt n ⟨j⟩ z := by
  by_cases h0 : j = 0
  · subst j
    exact cut_eq_iff f t ht n x z h
  rcases hj.eq_or_lt with he | hl
  · subst j
    exact ⟨fun _ => h, fun _ => Merger.p_terminal f t _ _⟩
  rw [p_cut, p_cut]
  apply cut_eq_iff f ⟨t.val - j⟩ (Nat.sub_pos_of_lt hl) n
  rw [remaining f t n x j hl.le, remaining f t n z j hl.le]
  exact h

/-- The marked literal vertex of an ordered collision. -/
def cutPair (x z : RingConfig A n) (h : f.ringAt n t x = f.ringAt n t z)
    (hne : x ≠ z) : Pair (f.Boundary t) :=
  ⟨(cut f t n x 0, cut f t n z 0), fun he => hne ((cut_eq_iff f t ht n x z h).mp he)⟩

theorem layer_le_iff (x z : RingConfig A n) (h : f.ringAt n t x = f.ringAt n t z)
    (hne : x ≠ z) (j : ℕ) (hj : j ≤ t.val) :
    (Merger.layer f t (cutPair f t ht n x z h hne)).val ≤ j ↔
      f.ringAt n ⟨j⟩ x = f.ringAt n ⟨j⟩ z :=
  (Merger.layer_le_iff f t ht _ j).trans (p_cut_iff f t ht n x z h j hj)

/-- The layer records the first common image of the two inputs. -/
theorem layer_eq_iff (x z : RingConfig A n) (h : f.ringAt n t x = f.ringAt n t z)
    (hne : x ≠ z) (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ t.val) :
    (Merger.layer f t (cutPair f t ht n x z h hne)).val = j ↔
      f.ringAt n ⟨j⟩ x = f.ringAt n ⟨j⟩ z ∧
      f.ringAt n ⟨j - 1⟩ x ≠ f.ringAt n ⟨j - 1⟩ z := by
  have gap (k : ℕ) : k = j ↔ k ≤ j ∧ ¬ k ≤ j - 1 := by omega
  exact (gap _).trans (and_congr (layer_le_iff f t ht n x z h hne j hjt)
    (not_congr (layer_le_iff f t ht n x z h hne (j - 1) (by omega))))

include ht in
/-- A consumer may already have the marked vertex, with its own proof of
inequality. The two ordered tracks suffice to apply the result. -/
theorem layer_eq_iff_of_val (q : Pair (f.Boundary t)) (x z : RingConfig A n)
    (hq : q.val = (cut f t n x 0, cut f t n z 0)) (h : f.ringAt n t x = f.ringAt n t z)
    (j : ℕ) (hj : 1 ≤ j) (hjt : j ≤ t.val) :
    (Merger.layer f t q).val = j ↔
      f.ringAt n ⟨j⟩ x = f.ringAt n ⟨j⟩ z ∧
      f.ringAt n ⟨j - 1⟩ x ≠ f.ringAt n ⟨j - 1⟩ z := by
  have hne : x ≠ z := by
    rintro rfl
    apply q.property
    rw [hq]
  have e : q = cutPair f t ht n x z h hne := Subtype.ext hq
  rw [e]
  exact layer_eq_iff f t ht n x z h hne j hj hjt

end P2A.RingMerger
