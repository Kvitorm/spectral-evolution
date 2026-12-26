import P2A.LabelCounts
import P2A.Cascade

/-! First-track input words on the literal ordered pair graph of a positive iterate.
Consumption runs from right to left. All graph restrictions retain edge names. -/
namespace P2A.InputLabels
open P2A.Core P2A.LabelCounts P2A.Walks Filter
open scoped Topology

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- Insert in the first boundary using the common output symbol. -/
def input (e : (Iterate.scan f t ht).Edge) : A :=
  (Iterate.rule f t ht).insert e.val.1.val.1 e.val.2

theorem output_eq (e : (Iterate.scan f t ht).Edge) :
    (Iterate.scan f t ht).label e =
      (Iterate.rule f t ht).perm e.val.1.val.1 (input f t ht e) :=
  ((Iterate.recover f t ht _ _ _).mp rfl).symm

/-- Compatibility with the bottom letter in the cascade representation. -/
theorem bottom_eq (e : (Iterate.scan f t ht).Edge) :
    Cascade.bottom f t (Cascade.R f t e.val.1.val.1) e.val.2 = input f t ht e :=
  Cascade.bottom_insert f t ht _ _

variable [DecidableEq (f.Boundary t)]

theorem head_eq (e : (Iterate.scan f t ht).Edge) :
    ((Iterate.Q f t ht).dst e).val.1 ⟨0, Nat.mul_pos f.positive ht⟩ = input f t ht e :=
  rfl

theorem input_resolving :
    RightResolving (Iterate.Q f t ht) (input f t ht) := by
  intro e e' hs ha
  apply output_resolving (Iterate.scan f t ht) e e' hs
  change e.val.1 = e'.val.1 at hs
  rw [output_eq, output_eq, hs, ha]

variable (D : Set (Pair (f.Boundary t))) [DecidablePred (· ∈ D)]
local notation "H" => (Graph.induced (Iterate.Q f t ht) D)
local notation "ins" => (fun e => input f t ht (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f t ht) (Subtype.val e))

theorem internal_input_resolving : RightResolving H ins :=
  induced_resolving _ _ (input_resolving f t ht) D

section Counts
variable [DecidableEq A]

theorem internal_input_bound : BoundedBy H ins (Fintype.card D) :=
  bounded_by_starts _ _ (internal_input_resolving f t ht D)

theorem internal_input_bounds (n : ℕ) :
    count H ins n ≤ (∑ x, ∑ y, ((H).adj ^ n) x y) ∧
    (∑ x, ∑ y, ((H).adj ^ n) x y) ≤ Fintype.card D * count H ins n :=
  bounds _ _ (internal_input_bound f t ht D) n

/-- The limit is ordinary along all lengths, with free endpoints. -/
theorem internal_input_root :
    Tendsto (fun n : ℕ => (count H ins n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (ENNReal.toReal (spectralRadius ℂ
        (RingHom.mapMatrix (Nat.castRingHom ℂ) (H).adj)))) :=
  resolving_root _ _ (internal_input_resolving f t ht D)

theorem spatial_input_count (n : ℕ) :
    ((language H ins n).image reverseWord).card = count H ins n :=
  spatial_count _ _ n

theorem spatial_input_root :
    Tendsto (fun n : ℕ =>
      (((language H ins n).image reverseWord).card : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (ENNReal.toReal (spectralRadius ℂ
        (RingHom.mapMatrix (Nat.castRingHom ℂ) (H).adj)))) := by
  simp only [spatial_input_count]
  exact internal_input_root f t ht D

end Counts

variable {x y : D} {n : ℕ}

/-- At scan index i the nearest i letters of the context come from earlier insertions.
The rest, if any, are from the first boundary at the starting pair. -/
theorem decode_context (p : (H).Walk x y n) (i : Fin n) (s : f.Boundary t)
    (recent : ∀ (j : Fin (f.span * t.val)) (l : Fin n), l.val + j.val + 1 = i.val →
      s j = LabelCounts.read H ins p l)
    (initial : ∀ j k : Fin (f.span * t.val), k.val + i.val = j.val →
      s j = x.val.val.1 k) :
    LabelCounts.read H outs p i = (Iterate.rule f t ht).perm s (LabelCounts.read H ins p i) := by
  induction p with
  | nil => exact Fin.elim0 i
  | @cons y n e p ih =>
    cases i using Fin.cases with
    | zero =>
      have he : s = ((H).src e).val.val.1 := funext fun j => initial j j rfl
      subst s
      simpa only [LabelCounts.read, Fin.cons_zero] using output_eq f t ht e.val
    | succ i =>
      simp only [LabelCounts.read, Fin.cons_succ]
      apply ih i
      · intro j l h
        have hr := recent j l.succ (by simp only [Fin.val_succ]; omega)
        simpa only [LabelCounts.read, Fin.cons_succ] using hr
      · intro j k h
        change s j = (Iterate.scan f t ht).step e.val.val.1.val.1 e.val.val.2 k
        rw [Iterate.update]
        split
        · rename_i hk
          have hr := recent j 0 (by simp only [Fin.val_zero, Fin.val_succ]; omega)
          simpa only [LabelCounts.read, Fin.cons_zero, input, Rule.insert, Iterate.rule] using hr
        · rename_i hk
          exact initial j ⟨k.val - 1, by omega⟩ (by simp only [Fin.val_succ]; omega)

/-- Consumption order. Only sites after at least wt earlier insertions are used. -/
theorem decode (p : (H).Walk x y n) (i : Fin n) (hi : f.span * t.val ≤ i.val) :
    LabelCounts.read H outs p i = (Iterate.rule f t ht).perm
      (fun j => LabelCounts.read H ins p ⟨i.val - (j.val + 1), by change _ < n; omega⟩) (LabelCounts.read H ins p i) := by
  apply decode_context f t ht D p i
  · intro j l h
    congr 1
    exact Fin.ext (by simp only; omega)
  · intro j k h
    omega

/-- Spatial order. The window starts at i and extends wt sites to the right. -/
theorem spatial_decode (p : (H).Walk x y n) (i : Fin n) (hi : i.val + f.span * t.val < n) :
    reverseWord (LabelCounts.read H outs p) i = (Iterate.rule f t ht).perm
      (fun j => reverseWord (LabelCounts.read H ins p) ⟨i.val + j.val + 1, by
        have hj : j.val < f.span * t.val := j.isLt
        change _ < n
        omega⟩) (reverseWord (LabelCounts.read H ins p) i) := by
  unfold reverseWord
  rw [decode f t ht D p i.rev (by rw [Fin.val_rev]; omega)]
  congr 2
  funext j
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- Any full line agreeing with the spatial input block gives these outputs
under the actual forward iterate. Nothing is required beyond the block. -/
theorem line_window (p : (H).Walk x y n) (z : Line A) (a : ℤ)
    (hz : ∀ j : Fin n, z (a + j.val) = reverseWord (LabelCounts.read H ins p) j)
    (i : Fin n) (hi : i.val + f.span * t.val < n) :
    reverseWord (LabelCounts.read H outs p) i = f.lineAt t z (a + i.val) := by
  rw [spatial_decode f t ht D p i hi, ← Iterate.onLine f t ht]
  unfold Rule.onLine
  rw [hz i]
  congr 2
  funext j
  have hj : j.val < f.span * t.val := j.isLt
  have he := hz ⟨i.val + j.val + 1, by omega⟩
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using he.symm

end P2A.InputLabels
