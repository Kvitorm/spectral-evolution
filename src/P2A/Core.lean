import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Function.Iterate

/-!
Finite interfaces for indexed cellular automata and deterministic scans.
A graph edge points from the current state to the next state.
For an inverse scan this means moving from site i to site i-1.
-/
namespace P2A.Core

universe u v u' v'

structure Width where
  val : ℕ
  pos : 0 < val

structure Depth where
  val : ℕ

structure ScanLength where
  val : ℕ

structure Layer (t : Depth) where
  val : ℕ
  pos : 0 < val
  le : val ≤ t.val

structure Row (t : Depth) where
  val : ℕ
  pos : 0 < val
  le : val ≤ t.val

/-- Rows are numbered from the output end of the stack. -/
def Row.layer {t : Depth} (i : Row t) : Layer t :=
  ⟨t.val - i.val + 1, Nat.succ_pos _, by
    have hp := i.pos
    have hl := i.le
    omega⟩

abbrev RingConfig (A : Type u) (n : Width) := Fin n.val → A
abbrev Line (A : Type u) := ℤ → A
abbrev Word (A : Type u) (k : ScanLength) := Fin k.val → A

/-- The declared span need not be minimal. The fixed-context permutation
acts on the leftmost input. Context index zero is the nearest right letter. -/
structure Rule (A : Type u) [Fintype A] where
  alphabet : 2 ≤ Fintype.card A
  span : ℕ
  positive : 0 < span
  perm : (Fin span → A) → Equiv.Perm A

namespace Rule
variable {A : Type u} [Fintype A] (f : Rule A)

def capacity : ℕ := Fintype.card A ^ f.span

abbrev Boundary (t : Depth) := Fin (f.span * t.val) → A

def onLine (x : Line A) : Line A :=
  fun i => f.perm (fun j => x (i + (j.val : ℤ) + 1)) (x i)

/-- Reduce each offset separately, retaining repetitions and the marked origin. -/
def onRing (n : Width) (x : RingConfig A n) : RingConfig A n :=
  fun i => f.perm (fun j => x ⟨(i.val + j.val + 1) % n.val, Nat.mod_lt _ n.pos⟩) (x i)

def lineAt (t : Depth) : Line A → Line A := f.onLine^[t.val]

def ringAt (n : Width) (t : Depth) : RingConfig A n → RingConfig A n :=
  (f.onRing n)^[t.val]

end Rule

namespace Fib
variable {X : Type u} [Fintype X] [DecidableEq X] (g : X → X)

/-- Size of the fiber at an output of the iterated endomap. -/
def size (t : Depth) (y : X) : ℕ :=
  (Finset.univ.filter fun x => g^[t.val] x = y).card

def bin (t : Depth) (a : ℕ) : ℕ :=
  (Finset.univ.filter fun y => size g t y = a).card

def deficit (t : Depth) : ℕ := bin g t 0

/-- Count both orders of each distinct pair. A zero fiber contributes zero. -/
def collisions (t : Depth) : ℕ :=
  ∑ y : X, size g t y * (size g t y - 1)

noncomputable def centered (t : Depth) (φ : ℕ → ℝ) : ℝ :=
  ∑ y : X, (φ (size g t y) - φ 1)

noncomputable def centeredBin (t : Depth) (a : ℕ) : ℝ :=
  centered g t (fun k => if k = a then 1 else 0)

def hasCap (M : ℕ) : Prop := 2 ≤ M ∧ ∀ y, size g ⟨1⟩ y ≤ M

noncomputable def J (M : ℕ) (t : Depth) : ℝ :=
  (collisions g t : ℝ) - 2 * (M : ℝ) * (deficit g t : ℝ)

def bad (t : Depth) : Finset X := Finset.univ.filter fun y => size g t y ≠ 1

def branching : Finset X := Finset.univ.filter fun y => 2 ≤ size g ⟨1⟩ (g y)

def exceptions (t : Depth) : ℕ := (bad g t ∩ branching g).card
end Fib

/-- Edge names distinguish parallel edges. Empty vertex and edge types are allowed. -/
structure Graph (V : Type u) (E : Type v) [Fintype V] [Fintype E] where
  src : E → V
  dst : E → V

namespace Graph
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- Row source, column target. Multiplication on a column sums over outgoing edges. -/
def adj [DecidableEq V] : Matrix V V ℕ :=
  Matrix.of fun i j => (Finset.univ.filter fun e => G.src e = i ∧ G.dst e = j).card

def internal (C : Set V) (e : E) : Prop := G.src e ∈ C ∧ G.dst e ∈ C

/-- Restrict vertices and keep all names of internal edges. -/
def induced (C : Set V) [DecidablePred (· ∈ C)] :
    Graph C {e : E // G.src e ∈ C ∧ G.dst e ∈ C} where
  src e := ⟨G.src e.val, e.property.1⟩
  dst e := ⟨G.dst e.val, e.property.2⟩

/-- Walks remember each edge and both endpoints. Index is edge count. -/
inductive Walk : V → V → ℕ → Type (max u v) where
  | nil (x : V) : Walk x x 0
  | cons {z : V} {n : ℕ} (e : E) (tail : Walk (G.dst e) z n) :
      Walk (G.src e) z (n + 1)

def reach (x y : V) : Prop := ∃ n, Nonempty (G.Walk x y n)

def component (x : V) : Set V := {y | G.reach x y ∧ G.reach y x}

def isSCC (C : Set V) : Prop := ∃ x, C = G.component x

def reaches (C D : Set V) : Prop := ∃ x ∈ C, ∃ y ∈ D, G.reach x y

def cyclic (C : Set V) : Prop :=
  G.isSCC C ∧ ∃ x ∈ C, ∃ n : ℕ, Nonempty (G.Walk x x (n + 1))

variable {W : Type u'} {D : Type v'} [Fintype W] [Fintype D]

/-- From upstairs G to the base B. The uniqueness is local at each source. -/
structure Lift (B : Graph W D) where
  vertex : V → W
  edge : E → D
  source : ∀ e, vertex (G.src e) = B.src (edge e)
  target : ∀ e, vertex (G.dst e) = B.dst (edge e)
  onto : Function.Surjective vertex
  outgoing : ∀ x d, B.src d = vertex x → ∃! e, G.src e = x ∧ edge e = d

end Graph

/-- A total machine with no cellular-automaton assumptions. -/
structure Machine (S : Type u) (A : Type v) [Fintype S] [Fintype A] where
  states : Nonempty S
  symbols : Nonempty A
  step : S → A → S

abbrev Pair (S : Type u) := {p : S × S // p.1 ≠ p.2}

namespace Machine
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] (m : Machine S A)

/-- Consume the word in increasing word-index order, starting with index zero. -/
def run {k : ScanLength} (s : S) (w : Word A k) : S :=
  (List.ofFn w).foldl m.step s

def resets {k : ScanLength} (w : Word A k) : Prop :=
  ∀ s t, m.run s w = m.run t w

noncomputable def nonresetCount (k : ScanLength) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Word A k => ¬ m.resets w).card

/-- A name consists of an ordered source pair and one common symbol.
A transition into the diagonal has no name in this type. -/
abbrev Edge := {e : Pair S × A //
  m.step e.1.val.1 e.2 ≠ m.step e.1.val.2 e.2}

def label (e : m.Edge) : A := e.val.2

def pairGraph [DecidableEq S] : Graph (Pair S) m.Edge where
  src e := e.val.1
  dst e := ⟨(m.step e.val.1.val.1 e.val.2, m.step e.val.1.val.2 e.val.2), e.property⟩
end Machine

namespace Rule
variable {A : Type u} [Fintype A] (f : Rule A)

/-- Recover the left input with a fixed right context. -/
def insert (s : Fin f.span → A) (y : A) : A := (f.perm s).symm y

/-- One step of right-to-left inversion. The old farthest letter is dropped. -/
def inverseScan : Machine (Fin f.span → A) A where
  states := by
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) f.alphabet)
    exact ⟨fun _ => a⟩
  symbols := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) f.alphabet)
  step s y i :=
    if i.val = 0 then f.insert s y
    else s ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
end Rule

end P2A.Core
