import P2A.SoficPresentation

/-!
# A fixed forbidden word for a proper subshift

Spatial words run from left to right. Scan words are their reversals.
No presentation of the smaller shift is required.
-/
namespace P2A.MissingWord
open P2A.Core P2A.Walks P2A.TwoSidedLabels P2A.SoficPresentation

universe u v w
variable {A : Type w} {m n : ℕ}

/-- Distinct spatial blocks, with arbitrary integer origin. -/
def spatialBlocks (Y : Set (Line A)) (n : ℕ) : Set (Word A ⟨n⟩) :=
  {b | ∃ y ∈ Y, ∃ a : ℤ, block y a n = b}

/-- A finite cover by coordinate disagreements gives a separating cylinder.
The symmetric interval includes zero even if the cover is empty. -/
theorem separate [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {Y : Set (Line A)} (hc : IsClosed Y) (hs : ∀ d : ℤ, shift d '' Y = Y)
    {x : Line A} (hx : x ∉ Y) :
    ∃ (m : ℕ) (a : ℤ), 0 < m ∧ block x a m ∉ spatialBlocks Y m := by
  let U : ℤ → Set (Line A) := fun i => {y | y i ≠ x i}
  have ho (i : ℤ) : IsOpen (U i) :=
    (isClosed_eq (continuous_apply i) (continuous_const (y := x i))).isOpen_compl
  have cover : Y ⊆ ⋃ i, U i := by
    intro y hy
    by_contra h
    apply hx
    have e : y = x := by
      funext i
      by_contra hi
      exact h (Set.mem_iUnion.mpr ⟨i, hi⟩)
    exact e ▸ hy
  obtain ⟨s, hsub⟩ := hc.isCompact.elim_finite_subcover U ho cover
  let r := s.sup Int.natAbs
  refine ⟨r+r+1, -(r : ℤ), by omega, ?_⟩
  rintro ⟨y, hy, b, h⟩
  have ht : shift (b + r) y ∈ Y := (hs (b + r)) ▸ Set.mem_image_of_mem _ hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub ht)
  obtain ⟨his, ne⟩ := Set.mem_iUnion.mp hi
  have bound : i.natAbs ≤ r := Finset.le_sup (f := Int.natAbs) his
  let k : Fin (r+r+1) := ⟨(i + r).toNat, by omega⟩
  have he := congrFun h k
  change y (b + ((i + r).toNat : ℤ)) = x (-(r : ℤ) + ((i + r).toNat : ℤ)) at he
  apply ne
  change y (i + (b + r)) = x i
  rw [show b + ((i + r).toNat : ℤ) = i + (b + r) by omega,
      show -(r : ℤ) + ((i + r).toNat : ℤ) = i by omega] at he
  exact he

/-- For a scan infix with left part p and right part q, its spatial
origin is a + |q|, i.e. a + (n - m - |p|). Both ends are allowed. -/
theorem infix_origin {z : Line A} {a : ℤ} {u : Word A ⟨m⟩}
    {p q : List A}
    (h : p ++ List.ofFn (reverseWord u) ++ q =
      List.ofFn (reverseWord (block z a n))) :
    p.length + m + q.length = n ∧ block z (a + q.length) m = u := by
  have len := congrArg List.length h
  simp only [List.length_append, List.length_ofFn] at len
  refine ⟨len, ?_⟩
  have e : q.reverse ++ List.ofFn u ++ p.reverse = List.ofFn (block z a n) := by
    simpa only [ofFn_reverseWord, List.reverse_append, List.reverse_reverse,
      List.append_assoc] using congrArg List.reverse h
  funext i
  have lt : q.length + i.val < (q.reverse ++ List.ofFn u).length := by
    simp only [List.length_append, List.length_reverse, List.length_ofFn]
    omega
  have eq := List.getElem_of_eq e (i := q.length + i.val)
    (by rw [List.length_append]; omega)
  rw [List.getElem_append_left lt, List.getElem_append_right (by simp),
    List.getElem_ofFn, List.getElem_ofFn] at eq
  simpa [block, add_assoc] using eq.symm

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq A] (G : Graph V E) (l : E → A)

/-- Restriction of a two-sided path gives a genuine finite scan walk.
No claim that arbitrary finite walks extend is needed. -/
theorem scan_mem {b : Word A ⟨n⟩} (hb : b ∈ blocks G l n) :
    reverseWord b ∈ LabelCounts.language G l n := by
  obtain ⟨_, ⟨p, rfl⟩, a, rfl⟩ := hb
  obtain ⟨x, y, q, hq⟩ := window (A := A) G p a n
  rw [hq l, reverseWord_involutive _]
  exact (LabelCounts.mem_language G l _).mpr ⟨⟨x, y, q⟩, rfl⟩

/-- Only distinct scan names are retained, even for a multigraph. -/
noncomputable def avoiding (w : Word A ⟨m⟩) (n : ℕ) : Finset (Word A ⟨n⟩) := by
  classical
  exact (LabelCounts.language G l n).filter fun v =>
    ¬ List.IsInfix (List.ofFn w) (List.ofFn v)

theorem mem_avoiding {w : Word A ⟨m⟩} {v : Word A ⟨n⟩} :
    v ∈ avoiding G l w n ↔ v ∈ LabelCounts.language G l n ∧
      ¬ List.IsInfix (List.ofFn w) (List.ofFn v) := by
  classical
  exact Finset.mem_filter

/-- All lengths use the same forbidden scan word, including n = 0. -/
theorem transfer {Y : Set (Line A)} (sub : Y ⊆ presented G l)
    {u : Word A ⟨m⟩} (hu : u ∉ spatialBlocks Y m)
    {b : Word A ⟨n⟩} (hb : b ∈ spatialBlocks Y n) :
    reverseWord b ∈ avoiding G l (reverseWord u) n := by
  obtain ⟨z, hz, a, rfl⟩ := hb
  apply (mem_avoiding G l).mpr
  refine ⟨scan_mem G l ⟨z, sub hz, a, rfl⟩, ?_⟩
  rintro ⟨p, q, h⟩
  exact hu ⟨z, hz, a + q.length, (infix_origin h).2⟩

/-- Count words rather than paths or pointed occurrences. -/
theorem count_le [Fintype A] {Y : Set (Line A)} {w : Word A ⟨m⟩}
    (h : ∀ b ∈ spatialBlocks Y n, reverseWord b ∈ avoiding G l w n) :
    Nat.card (spatialBlocks Y n) ≤ (avoiding G l w n).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun b : ↥(spatialBlocks Y n) =>
    (⟨reverseWord b.val, h _ b.property⟩ : ↥(avoiding G l w n)))
  intro b c eq
  exact Subtype.ext (reverseWord_involutive.injective (congrArg Subtype.val eq))

/-- The witness is selected before the block length. Its spatial name is u,
its scan name is reverseWord u. Only the larger shift is presented. -/
theorem missing [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    {Y : Set (Line A)} (hne : Y.Nonempty) (hc : IsClosed Y)
    (hs : ∀ d : ℤ, shift d '' Y = Y) (proper : Y ⊂ presented G l) :
    ∃ (m : ℕ) (u : Word A ⟨m⟩), 0 < m ∧ u ∈ blocks G l m ∧
      u ∉ spatialBlocks Y m ∧ reverseWord u ∈ LabelCounts.language G l m ∧
      ∀ n : ℕ, (∀ b ∈ spatialBlocks Y n, reverseWord b ∈ avoiding G l (reverseWord u) n) ∧
        0 < Nat.card (spatialBlocks Y n) ∧
        Nat.card (spatialBlocks Y n) ≤ (avoiding G l (reverseWord u) n).card := by
  classical
  obtain ⟨x, hx, hxy⟩ := Set.exists_of_ssubset proper
  obtain ⟨m, a, hm, hu⟩ := separate hc hs hxy
  have mem : block x a m ∈ blocks G l m := ⟨x, hx, a, rfl⟩
  refine ⟨m, block x a m, hm, mem, hu, scan_mem G l mem, ?_⟩
  intro n
  have all : ∀ b ∈ spatialBlocks Y n, reverseWord b ∈ avoiding G l
      (reverseWord (block x a m)) n := fun _ hb => transfer G l proper.1 hu hb
  refine ⟨all, ?_, count_le G l all⟩
  obtain ⟨y, hy⟩ := hne
  rw [Nat.card_eq_fintype_card, Fintype.card_pos_iff]
  exact ⟨⟨block y 0 n, y, hy, 0, rfl⟩⟩

end P2A.MissingWord

