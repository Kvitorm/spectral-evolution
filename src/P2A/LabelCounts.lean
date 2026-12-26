import P2A.NonresetGrowth

/-! Finite label languages of named walks, with both endpoints free. -/
namespace P2A.LabelCounts
open P2A.Core P2A.Walks Filter
open scoped Topology

universe u v w
variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (label : E → A)

/-- The edge sequence is read in consumption order. -/
def read {x y : V} {n : ℕ} : G.Walk x y n → Word A ⟨n⟩
  | .nil _ => Fin.elim0
  | .cons e p => Fin.cons (label e) (read p)

/-- Both the starting vertex and the terminal vertex are recorded. -/
abbrev Path (n : ℕ) := Σ x, Σ y, G.Walk x y n

def word {n : ℕ} (p : Path G n) : Word A ⟨n⟩ := read G label p.2.2

/-- Equality of labels on edges out of the same vertex forces equality of names. -/
def RightResolving : Prop :=
  ∀ e f : E, G.src e = G.src f → label e = label f → e = f

theorem walk_unique (h : RightResolving G label)
    {x y x' y' : V} {n : ℕ} (p : G.Walk x y n) (q : G.Walk x' y' n)
    (hs : x = x') (hw : read G label p = read G label q) :
    y = y' ∧ HEq p q := by
  induction p generalizing x' y' with
  | nil x =>
    cases q with
    | nil => subst x; exact ⟨rfl, HEq.rfl⟩
  | @cons y n e p ih =>
    cases q with
    | cons f q =>
      have pair : (label e, read G label p) = (label f, read G label q) :=
        (Fin.consEquiv (fun _ : Fin (n+1) => A)).injective hw
      obtain ⟨he, ht⟩ := Prod.mk.inj pair
      have ef := h e f hs he
      subst f
      obtain ⟨rfl, hp⟩ := ih q rfl ht
      cases eq_of_heq hp
      exact ⟨rfl, HEq.rfl⟩

theorem path_unique (h : RightResolving G label) {n : ℕ} (p q : Path G n)
    (hs : p.1 = q.1) (hw : word G label p = word G label q) : p = q := by
  rcases p with ⟨x, y, p⟩
  rcases q with ⟨x', y', q⟩
  change x = x' at hs
  subst x'
  obtain ⟨rfl, ht⟩ := walk_unique G label h p q rfl hw
  cases eq_of_heq ht
  rfl

theorem induced_resolving (h : RightResolving G label) (S : Set V)
    [DecidablePred (· ∈ S)] :
    RightResolving (G.induced S) (fun e => label e.val) := by
  intro e f hs hl
  exact Subtype.ext (h _ _ (congrArg (fun x : S => x.val) hs) hl)

section Counts
variable [DecidableEq V]
attribute [local instance] P2A.Walks.walkEnum

theorem path_card (n : ℕ) :
    Fintype.card (Path G n) = ∑ x, ∑ y, (G.adj ^ n) x y := by
  simp only [Path, Fintype.card_sigma, pow_apply]

variable [DecidableEq A]

/-- Image of all paths. Duplicate label sequences contribute once. -/
def language (n : ℕ) : Finset (Word A ⟨n⟩) :=
  Finset.univ.image (word G label (n := n))

def count (n : ℕ) : ℕ := (language G label n).card

/-- Multiplicity counts all named paths giving one specified word. -/
def multiplicity (n : ℕ) (a : Word A ⟨n⟩) : ℕ :=
  (Finset.univ.filter fun p : Path G n => word G label p = a).card

def BoundedBy (B : ℕ) : Prop := ∀ n a, multiplicity G label n a ≤ B

theorem mem_language {n : ℕ} (a : Word A ⟨n⟩) :
    a ∈ language G label n ↔ ∃ p : Path G n, word G label p = a := by
  simp [language]

theorem total_eq_sum (n : ℕ) :
    (∑ x, ∑ y, (G.adj ^ n) x y) =
      ∑ a ∈ language G label n, multiplicity G label n a := by
  rw [← path_card]
  exact Finset.card_eq_sum_card_image (word G label) (Finset.univ : Finset (Path G n))

theorem bounds {B : ℕ} (h : BoundedBy G label B) (n : ℕ) :
    count G label n ≤ (∑ x, ∑ y, (G.adj ^ n) x y) ∧
    (∑ x, ∑ y, (G.adj ^ n) x y) ≤ B * count G label n := by
  constructor
  · rw [← path_card]
    exact Finset.card_image_le
  · rw [total_eq_sum G label]
    calc
      _ ≤ ∑ _a ∈ language G label n, B := Finset.sum_le_sum fun a _ => h n a
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]; rfl

/-- A word fiber injects into the set of starting vertices. -/
theorem bounded_by_starts (h : RightResolving G label) :
    BoundedBy G label (Fintype.card V) := by
  intro n a
  unfold multiplicity
  rw [← Fintype.card_subtype]
  apply Fintype.card_le_of_injective (fun p => p.val.1)
  intro p q hs
  exact Subtype.ext (path_unique G label h p.val q.val hs (p.property.trans q.property.symm))

theorem resolving_bound (h : RightResolving G label) :
    BoundedBy G label (max 1 (Fintype.card V)) :=
  fun n a => (bounded_by_starts G label h n a).trans (le_max_right _ _)

/-- Spatial reading reverses the entire word by a bijection. -/
theorem spatial_count (n : ℕ) :
    ((language G label n).image reverseWord).card = count G label n :=
  Finset.card_image_of_injective _ reverseWord_involutive.injective

local notation "rad[" M "]" =>
  ENNReal.toReal (spectralRadius ℂ (RingHom.mapMatrix (Nat.castRingHom ℂ) M))

theorem count_root {B : ℕ} (hB : 0 < B) (h : BoundedBy G label B) :
    Tendsto (fun n : ℕ => (count G label n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 rad[G.adj]) := by
  refine NonresetGrowth.root_transfer
    (fun n => ((∑ x, ∑ y, (G.adj ^ n) x y : ℕ) : ℝ))
    (fun n => (count G label n : ℝ)) 1 (B : ℝ) one_pos (by exact_mod_cast hB)
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) ?_ ?_
    (NonresetGrowth.total_root G.adj)
  · intro n
    rw [one_mul]
    exact Nat.cast_le.mpr (bounds G label h n).1
  · intro n
    have hn := (Nat.cast_le (α := ℝ)).mpr (bounds G label h n).2
    rw [Nat.cast_mul] at hn
    exact hn

theorem resolving_root (h : RightResolving G label) :
    Tendsto (fun n : ℕ => (count G label n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 rad[G.adj]) :=
  count_root G label (by omega) (resolving_bound G label h)

end Counts

section Output
variable {S : Type u} [Fintype S] [Fintype A] [DecidableEq S] (m : Machine S A)

/-- The name in the surviving pair graph consists of the source and output symbol. -/
theorem output_resolving : RightResolving m.pairGraph m.label := by
  intro e f hs hl
  exact Subtype.ext (Prod.ext hs hl)

variable (D : Set (Pair S)) [DecidablePred (· ∈ D)]

theorem internal_output_resolving :
    RightResolving (m.pairGraph.induced D) (fun e => m.label e.val) :=
  induced_resolving m.pairGraph m.label (output_resolving m) D

variable [DecidableEq A]

theorem internal_output_bound :
    BoundedBy (m.pairGraph.induced D) (fun e => m.label e.val) (Fintype.card D) :=
  bounded_by_starts _ _ (internal_output_resolving m D)

theorem internal_output_root :
    Tendsto (fun n : ℕ =>
      (count (m.pairGraph.induced D) (fun e => m.label e.val) n : ℝ) ^ (1 / (n : ℝ)))
      atTop (𝓝 (ENNReal.toReal (spectralRadius ℂ
        (RingHom.mapMatrix (Nat.castRingHom ℂ) (m.pairGraph.induced D).adj)))) :=
  resolving_root _ _ (internal_output_resolving m D)

end Output

end P2A.LabelCounts
