import P2A.RecodedPresentation

/-! Named path multiplicity under fixed-depth forward recoding. -/
namespace P2A.RecodedMultiplicity
open P2A.Core P2A.Walks P2A.LabelCounts P2A.RecodedPresentation
open scoped Classical
attribute [local instance] P2A.Walks.walkEnum

universe u v w
variable {V : Type u} {E : Type v} {A : Type w}
  [Fintype V] [Fintype E] [DecidableEq V] [Fintype A]
  (G : Graph V E) (l : E → A) (f : Rule A) (j : ℕ)
local notation "d" => (j * f.span)
local notation "H" => (WindowGraph.graph G d)
local notation "L" => (RecodedPresentation.label G l f j)

/-- Spatial letter i+k is offset d-k in the window at scan index i.rev. -/
theorem encode_recode {n : ℕ} (p : Path H n) :
    Collar.recode f j n (reverseWord (word G l (WindowGraph.encode G d p))) =
      reverseWord (word H L p) := by
  let v := reverseWord (word G l (WindowGraph.encode G d p))
  funext i
  let q := word H id p i.rev
  have block (k : Fin (1+d)) :
      v ⟨i.val+k.val, by change _ < n+d; omega⟩ = reverseNames G l d q k := by
    let a : Fin (n+d) := ⟨i.val+k.val, by omega⟩
    let b : Fin (d+1) := ⟨d-k.val, by omega⟩
    have off : a.rev = (⟨i.rev.val+b.val, by omega⟩ : Fin (n+d)) := by
      apply Fin.ext
      change n+d-(i.val+k.val+1) = n-(i.val+1)+(d-k.val)
      omega
    change word G l (WindowGraph.encode G d p) a.rev = l (word G id q b)
    rw [off]
    exact (TwoSidedLabels.read_names G l _ _).trans
      (congrArg l (WindowGraph.encode_window G d p i.rev b))
  have ctx : Collar.context f j n v i =
      Collar.context f j 1 (reverseNames G l d q) 0 := by
    funext k
    have hk : k.val < d := (Nat.mul_comm f.span j) ▸ k.isLt
    simpa only [Collar.context, Fin.val_zero, Nat.zero_add, Nat.add_assoc] using
      block ⟨k.val+1, by omega⟩
  change Collar.recode f j n v i = LabelCounts.read H L p.2.2 i.rev
  rw [TwoSidedLabels.read_names]
  change Collar.recode f j n v i = Collar.recode f j 1 (reverseNames G l d q) 0
  unfold Collar.recode
  rw [ctx]
  exact congrArg (Iterate.action f j (Collar.context f j 1 (reverseNames G l d q) 0))
    (block 0)

variable [DecidableEq A]

/-- Group paths by the entire original scan word. Within each group the
encoding is injective on paths, even when labels do not identify edges. -/
theorem bounded {K : ℕ} (h : BoundedBy G l K) :
    BoundedBy H L (K * Fintype.card A ^ d) := by
  intro n y
  let S := Finset.univ.filter fun p : Path H n => word H L p = y
  let enc := WindowGraph.encode G d (n := n)
  let old := fun p : Path H n => word G l (enc p)
  have words : (S.image old).card ≤ Fintype.card A ^ d := by
    have fixed (a : ↥(S.image old)) :
        Collar.recode f j n (reverseWord a.val) = reverseWord y := by
      obtain ⟨p, hp, eq⟩ := Finset.mem_image.mp a.property
      rw [← eq]
      exact (encode_recode G l f j p).trans
        (congrArg reverseWord (Finset.mem_filter.mp hp).2)
    rw [← Fintype.card_coe]
    apply le_trans _ (Collar.card_le_of_constant f j n (reverseWord y)
      (fun v => Collar.recode f j n v = reverseWord y) (fun _ h₀ => h₀))
    apply Fintype.card_le_of_injective
      (fun a : ↥(S.image old) => (⟨reverseWord a.val, fixed a⟩ :
        {v // Collar.recode f j n v = reverseWord y}))
    intro a b hab
    exact Subtype.ext (reverseWord_involutive.injective (congrArg Subtype.val hab))
  change S.card ≤ _
  calc
    _ = ∑ a ∈ S.image old, (S.filter fun p => old p = a).card :=
      Finset.card_eq_sum_card_image old S
    _ ≤ ∑ _a ∈ S.image old, K := by
      apply Finset.sum_le_sum
      intro a _
      apply le_trans _ (h (n+d) a)
      unfold LabelCounts.multiplicity
      apply Finset.card_le_card_of_injOn enc
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · exact enc.injective.injOn
    _ = K * (S.image old).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left K words

/-- Apply the bound to the one-step output graph. Cyclicity is needed for
the shift interpretation, but the path estimate holds for every restriction. -/
theorem output (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)]
    [DecidableEq (f.Boundary ⟨1⟩)] :
    BoundedBy (WindowGraph.graph ((Iterate.Q f ⟨1⟩ one_pos).induced D) d)
      (RecodedPresentation.label ((Iterate.Q f ⟨1⟩ one_pos).induced D)
        (fun e => (Iterate.scan f ⟨1⟩ one_pos).label e.val) f j)
      (Fintype.card D * Fintype.card A ^ d) :=
  bounded _ _ f j (internal_output_bound (Iterate.scan f ⟨1⟩ one_pos) D)

end P2A.RecodedMultiplicity

