import P2A.Iterate
import P2A.Walks

/-! Ring fibers as the fixed boundaries of one reversed scan. -/
namespace P2A.RingBoundary

open P2A.Core

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
  (n : Width)

/-- The ordered d letters starting at i. In particular, cut zero is immediately
right of the last site. This definition permits repeated samples. -/
def cut (x : RingConfig A n) (i : ℕ) : f.Boundary t :=
  fun j => x ⟨(i + j.val) % n.val, Nat.mod_lt _ n.pos⟩

theorem cut_period (x : RingConfig A n) (i : ℕ) :
    cut f t n x (n.val + i) = cut f t n x i := by
  funext j
  simp only [cut, Nat.add_assoc, Nat.add_mod_left]

/-- Make the marked spatial word into a scan word. -/
def labels (y : RingConfig A n) : Word A ⟨n.val⟩ :=
  Walks.reverseWord (k := ⟨n.val⟩) y

/-- State after reading the suffix n−1, ..., i, starting from s. -/
def suffix (y : RingConfig A n) (s : f.Boundary t) (i : ℕ) : f.Boundary t :=
  ((List.ofFn y).drop i).reverse.foldl (Iterate.scan f t ht).step s

theorem suffix_end (y : RingConfig A n) (s : f.Boundary t) :
    suffix f t ht n y s n.val = s := by
  simp [suffix, List.drop_eq_nil_of_le]

theorem suffix_zero (y : RingConfig A n) (s : f.Boundary t) :
    suffix f t ht n y s 0 = (Iterate.scan f t ht).run s (labels n y) := by
  rw [labels, Walks.run_reverse]
  simp only [suffix, List.drop_zero]

theorem suffix_step (y : RingConfig A n) (s : f.Boundary t) (i : ℕ) (hi : i < n.val) :
    suffix f t ht n y s i =
      (Iterate.scan f t ht).step (suffix f t ht n y s (i+1)) (y ⟨i, hi⟩) := by
  have h : i < (List.ofFn y).length := by simpa using hi
  unfold suffix
  rw [List.drop_eq_getElem_cons h, List.getElem_ofFn, List.reverse_cons,
    List.foldl_append]
  rfl

/-- Shift by a whole width to cover site zero with the same predecessor
identity as other sites. Here i may be any nonnegative representative. -/
theorem cut_step (x : RingConfig A n) (i : ℕ) :
    (Iterate.scan f t ht).step (cut f t n x (i+1))
      (f.ringAt n t x ⟨i % n.val, Nat.mod_lt _ n.pos⟩) = cut f t n x i := by
  have hw (a : ℕ) :
      Iterate.window f t.val (fun k => x ⟨k % n.val, Nat.mod_lt _ n.pos⟩) a =
      cut f t n x (a+1) := by
    funext j
    simp only [Iterate.window, cut, show a + j.val + 1 = a + 1 + j.val by omega]
  have h := Iterate.scan_ring f t ht n x (n.val - 1 + i)
  have e : n.val - 1 + i + 1 = n.val + i := by
    have := n.pos
    omega
  rw [hw, hw, e, Nat.add_assoc n.val i 1, cut_period, cut_period] at h
  simpa only [Nat.add_mod_left] using h

/-- All suffix states of a genuine preimage are forced, up to the empty
suffix where cut n and cut zero agree. -/
theorem suffix_cut (x y : RingConfig A n) (hx : f.ringAt n t x = y)
    (i : ℕ) (hi : i ≤ n.val) :
    suffix f t ht n y (cut f t n x 0) i = cut f t n x i := by
  subst y
  refine Nat.decreasingInduction (n := n.val)
    (motive := fun k _ => suffix f t ht n (f.ringAt n t x) (cut f t n x 0) k =
      cut f t n x k) ?_ ?_ hi
  · intro k hk ih
    rw [suffix_step f t ht n _ _ k hk, ih]
    simpa only [Nat.mod_eq_of_lt hk] using cut_step f t ht n x k
  · exact (suffix_end f t ht n _ _).trans (cut_period f t n x 0).symm

abbrev Fiber (y : RingConfig A n) := {x : RingConfig A n // f.ringAt n t x = y}

abbrev Fixed (y : RingConfig A n) :=
  {s : f.Boundary t // (Iterate.scan f t ht).run s (labels n y) = s}

def encode (y : RingConfig A n) (x : Fiber f t n y) : Fixed f t ht n y :=
  ⟨cut f t n x.val 0, by
    rw [← suffix_zero]
    exact suffix_cut f t ht n x.val y x.property 0 (Nat.zero_le _)⟩

/-- Collect the inserted letters, whether or not the proposed boundary closes. -/
def decode (y : RingConfig A n) (s : f.Boundary t) : RingConfig A n :=
  fun i => suffix f t ht n y s i.val ⟨0, Nat.mul_pos f.positive ht⟩

theorem decode_cut (x y : RingConfig A n) (hx : f.ringAt n t x = y) :
    decode f t ht n y (cut f t n x 0) = x := by
  funext i
  unfold decode
  rw [suffix_cut f t ht n x y hx i.val i.isLt.le]
  simp only [cut, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Fin.eta]

theorem encode_injective (y : RingConfig A n) : Function.Injective (encode f t ht n y) := by
  intro x z h
  apply Subtype.ext
  have e : cut f t n x.val 0 = cut f t n z.val 0 := congrArg Subtype.val h
  exact (decode_cut f t ht n _ _ x.property).symm.trans
    ((congrArg (decode f t ht n y) e).trans (decode_cut f t ht n _ _ z.property))

theorem fiber_card [DecidableEq A] (y : RingConfig A n) :
    Fib.size (f.onRing n) t y = Fintype.card (Fiber f t n y) := by
  unfold Fiber
  rw [Fintype.card_subtype]
  rfl

theorem boundary_card :
    Fintype.card (f.Boundary t) = (Fintype.card A) ^ (f.span * t.val) := by
  unfold Rule.Boundary
  rw [Fintype.card_fun, Fintype.card_fin]

include ht in
theorem fiber_bound [DecidableEq A] (y : RingConfig A n) :
    Fib.size (f.onRing n) t y ≤ (Fintype.card A) ^ (f.span * t.val) := by
  rw [fiber_card, ← boundary_card f t]
  exact Fintype.card_le_of_injective (fun x => (encode f t ht n y x).val)
    (Subtype.val_injective.comp (encode_injective f t ht n y))

include ht in
theorem fiber_cap [DecidableEq A] (y : RingConfig A n) :
    Fib.size (f.onRing n) t y ≤ f.capacity ^ t.val := by
  simpa only [Rule.capacity, pow_mul] using fiber_bound f t ht n y

/-- Extend a closed run periodically. Its value at i is the state after
reading the label at site i, ready for the site immediately to its left. -/
def turn (y : RingConfig A n) (s : Fixed f t ht n y) (i : ℕ) : f.Boundary t :=
  suffix f t ht n y s.val (i % n.val)

/-- Only closure licenses replacing the empty suffix by the full scan. -/
theorem turn_eq (y : RingConfig A n) (s : Fixed f t ht n y) (i : ℕ) (hi : i ≤ n.val) :
    turn f t ht n y s i = suffix f t ht n y s.val i := by
  rcases hi.eq_or_lt with rfl | h
  · unfold turn
    rw [Nat.mod_self, suffix_zero, suffix_end]
    exact s.property
  · unfold turn
    rw [Nat.mod_eq_of_lt h]

theorem turn_step (y : RingConfig A n) (s : Fixed f t ht n y) (i : ℕ) :
    turn f t ht n y s i =
      (Iterate.scan f t ht).step (turn f t ht n y s (i+1))
        (y ⟨i % n.val, Nat.mod_lt _ n.pos⟩) := by
  have h := suffix_step f t ht n y s.val (i % n.val) (Nat.mod_lt _ n.pos)
  rw [← turn_eq f t ht n y s (i % n.val + 1) (Nat.mod_lt _ n.pos)] at h
  simpa only [turn, Nat.mod_add_mod] using h

/-- Every slot is forced by a preceding insertion. Induction on the slot
index traverses as many copies of the scan word as necessary. -/
theorem forced (y : RingConfig A n) (s : Fixed f t ht n y)
    (i j : ℕ) (hj : j < f.span * t.val) :
    turn f t ht n y s i ⟨j, hj⟩ =
      decode f t ht n y s.val ⟨(i + j) % n.val, Nat.mod_lt _ n.pos⟩ := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [turn_step f t ht n y s i, Iterate.update, if_neg (Nat.succ_ne_zero j)]
    simpa only [show i + (j+1) = i+1+j by omega] using
      ih (i+1) (Nat.lt_of_succ_lt hj)

theorem turn_cut (y : RingConfig A n) (s : Fixed f t ht n y) (i : ℕ) :
    turn f t ht n y s i = cut f t n (decode f t ht n y s.val) i :=
  funext fun j => forced f t ht n y s i j.val j.isLt

theorem cut_decode (y : RingConfig A n) (s : Fixed f t ht n y) :
    cut f t n (decode f t ht n y s.val) 0 = s.val := by
  rw [← turn_cut, turn_eq f t ht n y s 0 (Nat.zero_le _), suffix_zero]
  exact s.property

/-- The head equation gives the local rule at each marked site, since its
whole right context has just been identified with the periodic input. -/
theorem decode_output (y : RingConfig A n) (s : Fixed f t ht n y) :
    f.ringAt n t (decode f t ht n y s.val) = y := by
  rw [← Iterate.onRing f t ht n]
  funext i
  have h := congrFun (turn_step f t ht n y s i.val)
    ⟨0, Nat.mul_pos f.positive ht⟩
  rw [Iterate.update, if_pos rfl] at h
  have head : (Iterate.rule f t ht).insert (turn f t ht n y s (i.val+1)) (y i) =
      decode f t ht n y s.val i := by
    simpa only [turn, Nat.mod_eq_of_lt i.isLt, Fin.eta, decode, Rule.insert,
      Iterate.rule] using h.symm
  have hlocal := (Iterate.recover f t ht _ _ _).mp head
  have context : cut f t n (decode f t ht n y s.val) (i.val+1) =
      fun j => decode f t ht n y s.val
        ⟨(i.val + j.val + 1) % n.val, Nat.mod_lt _ n.pos⟩ := by
    funext j
    simp only [cut, Nat.add_right_comm i.val 1]
  rw [turn_cut, context] at hlocal
  exact hlocal

/-- Marked antecedents correspond to fixed states, without orbit quotients. -/
def fiberEquiv (y : RingConfig A n) : Fiber f t n y ≃ Fixed f t ht n y where
  toFun := encode f t ht n y
  invFun s := ⟨decode f t ht n y s.val, decode_output f t ht n y s⟩
  left_inv x := Subtype.ext (decode_cut f t ht n _ y x.property)
  right_inv s := Subtype.ext (cut_decode f t ht n y s)

theorem fiber_fixed_card [DecidableEq A] (y : RingConfig A n) :
    Fib.size (f.onRing n) t y =
      Fintype.card {s : f.Boundary t //
        (Iterate.scan f t ht).run s (Walks.reverseWord (k := ⟨n.val⟩) y) = s} :=
  (fiber_card f t n y).trans (Fintype.card_congr (fiberEquiv f t ht n y))

theorem fiber_fixed_count [DecidableEq A] (y : RingConfig A n) :
    Fib.size (f.onRing n) t y =
      (Finset.univ.filter fun s : f.Boundary t =>
        (Iterate.scan f t ht).run s (Walks.reverseWord (k := ⟨n.val⟩) y) = s).card := by
  rw [fiber_fixed_card f t ht n y, Fintype.card_subtype]

/-- Criterion on an arbitrary proposed initial boundary at the marked cut. -/
theorem fixed_iff (y : RingConfig A n) (s : f.Boundary t) :
    (Iterate.scan f t ht).run s (Walks.reverseWord (k := ⟨n.val⟩) y) = s ↔
      ∃! x : RingConfig A n, f.ringAt n t x = y ∧ cut f t n x 0 = s := by
  constructor
  · intro hs
    let z : Fixed f t ht n y := ⟨s, hs⟩
    refine ⟨decode f t ht n y s, ⟨decode_output f t ht n y z, cut_decode f t ht n y z⟩, ?_⟩
    rintro x ⟨hx, hc⟩
    rw [← hc]
    exact (decode_cut f t ht n x y hx).symm
  · rintro ⟨x, ⟨hx, rfl⟩, _⟩
    exact (encode f t ht n y ⟨x, hx⟩).property

/-- One-step specialization in the form used by the fiber API. -/
theorem hasCap [DecidableEq A] : Fib.hasCap (f.onRing n) f.capacity := by
  refine ⟨f.alphabet.trans (Nat.le_self_pow f.positive.ne' _), ?_⟩
  intro y
  simpa using fiber_cap f ⟨1⟩ (by decide) n y

end P2A.RingBoundary
