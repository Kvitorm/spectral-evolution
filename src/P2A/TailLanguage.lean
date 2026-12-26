import P2A.LabelsClosure

/-! Right tails, spatial languages and entropy rigidity on two-sided lines. -/
namespace P2A.TailLanguage
open P2A.Core P2A.Collar P2A.SoficPresentation P2A.TwoSidedLabels
open P2A.BlockEntropyLimit

universe u
variable {A : Type u} {Z T : Set (Line A)} {x : Line A} {b : ℤ}

section Closed
variable [Fintype A] [TopologicalSpace A] [DiscreteTopology A]

/-- The separating cylinder in MissingWord uses precisely the spatial
blocks of Collar, including their arbitrary integer origins. -/
theorem mem_of_blocks (hc : IsClosed T) (hi : ∀ d : ℤ, shift d '' T = T)
    (hb : ∀ n : ℕ, 0 < n → ∀ a : ℤ, readBlock n x a ∈ language n T) : x ∈ T := by
  by_contra hn
  obtain ⟨n, a, hp, hbad⟩ := MissingWord.separate hc hi hn
  exact hbad (hb n hp a)

/-- Only the target needs closedness and shift invariance. -/
theorem subset_of_language (hc : IsClosed T) (hi : ∀ d : ℤ, shift d '' T = T)
    (hl : ∀ n : ℕ, language n Z ⊆ language n T) : Z ⊆ T := by
  intro z hz
  apply mem_of_blocks hc hi
  exact fun n _ a => hl n ⟨z, hz, a, rfl⟩

end Closed

/-- Every admissible word starts arbitrarily far to the right in x.
This occurrence condition alone does not require membership of x. -/
def Recurs (Z : Set (Line A)) (x : Line A) : Prop :=
  ∀ (n : ℕ) (w : Fin n → A), w ∈ language n Z →
    ∀ c : ℤ, ∃ a : ℤ, c ≤ a ∧ readBlock n x a = w

/-- A right-transitive point of Z. -/
def RightTransitive (Z : Set (Line A)) (x : Line A) : Prop :=
  x ∈ Z ∧ Recurs Z x

/-- One cutoff for all lengths. The witnessing line of T may depend
on both the length and the starting site. -/
def Tail (T : Set (Line A)) (x : Line A) (b : ℤ) : Prop :=
  ∀ a : ℤ, b ≤ a → ∀ n : ℕ, readBlock n x a ∈ language n T

theorem language_of_tail (hr : Recurs Z x) (ht : Tail T x b) :
    ∀ n : ℕ, language n Z ⊆ language n T := by
  intro n w hw
  obtain ⟨a, ha, he⟩ := hr n w hw b
  rw [← he]
  exact ht a ha n

theorem subset_of_tail [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (hc : IsClosed T) (hi : ∀ d : ℤ, shift d '' T = T)
    (hr : Recurs Z x) (ht : Tail T x b) : Z ⊆ T :=
  subset_of_language hc hi (language_of_tail hr ht)

section Components
variable [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
  (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
  (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "U" => (presented H ins)
local notation "Y" => (presented H outs)

/-- Three targets, all built from the same cyclic one-step component. -/
theorem component_subset (hD : Graph.cyclic Q D)
    (which : T = U ∨ T = Y ∨ ∃ j : ℕ, T = f.lineAt ⟨j⟩ '' Y)
    (hr : Recurs Z x) (ht : Tail T x b) : Z ⊆ T := by
  have hs : IrreducibleSofic.{u,u,u} T := by
    rcases which with h | h | ⟨j, h⟩
    · rw [h]
      exact (LabelsClosure.base f D hD).1
    · rw [h]
      exact (LabelsClosure.base f D hD).2.1
    · rw [h]
      exact LabelsClosure.recoded_sofic f D hD j
  exact subset_of_tail hs.closed hs.invariant hr ht

/-- Entropy comparison is an explicit premise. No criticality is assumed. -/
theorem component_eq (hD : Graph.cyclic Q D)
    (which : T = U ∨ T = Y ∨ ∃ j : ℕ, T = f.lineAt ⟨j⟩ '' Y)
    (hr : Recurs Z x) (ht : Tail T x b)
    (hne : Z.Nonempty) (hc : IsClosed Z) (hi : ∀ d : ℤ, shift d '' Z = Z)
    (he : entropy T ≤ entropy Z) : Z = T :=
  LabelsClosure.rigidity f D hD which hne hc hi
    (component_subset f D hD which hr ht) he

end Components

/-- Translating the observed line by d moves the cutoff from b to b-d. -/
theorem shift_tail (d : ℤ) (ht : Tail T x b) : Tail T (shift d x) (b-d) := by
  intro a ha n
  have eq : readBlock n (shift d x) a = readBlock n x (a+d) := by
    funext i
    change x (a + i.val + d) = x (a + d + i.val)
    rw [add_right_comm]
  rw [eq]
  exact ht (a+d) (by omega) n

variable [Fintype A] (f : Rule A) (j : ℕ)

/-- The collar extends only to the right, so the starting site is unchanged. -/
theorem image_tail (ht : Tail T x b) :
    Tail (f.lineAt ⟨j⟩ '' T) (f.lineAt ⟨j⟩ x) b := by
  intro a ha n
  rw [← recode_language f j n T]
  exact ⟨_, ht a ha (n + j * f.span), recode_readBlock f j n x a⟩

/-- A fixed forward image preserves right-transitivity relative to the image. -/
theorem image_transitive (hr : RightTransitive Z x) :
    RightTransitive (f.lineAt ⟨j⟩ '' Z) (f.lineAt ⟨j⟩ x) := by
  refine ⟨Set.mem_image_of_mem _ hr.1, ?_⟩
  intro n w hw c
  rw [← recode_language f j n Z] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  obtain ⟨a, ha, he⟩ := hr.2 _ v hv c
  refine ⟨a, ha, ?_⟩
  rw [← recode_readBlock f j n x a, he]

/-- Only the image point needs to be right-transitive in Z. -/
theorem subset_of_image_tail [TopologicalSpace A] [DiscreteTopology A]
    (hc : IsClosed (f.lineAt ⟨j⟩ '' T))
    (hi : ∀ d : ℤ, shift d '' (f.lineAt ⟨j⟩ '' T) = f.lineAt ⟨j⟩ '' T)
    (hr : RightTransitive Z (f.lineAt ⟨j⟩ x)) (ht : Tail T x b) :
    Z ⊆ f.lineAt ⟨j⟩ '' T :=
  subset_of_tail hc hi hr.2 (image_tail f j ht)

end P2A.TailLanguage
