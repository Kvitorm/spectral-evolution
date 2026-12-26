import P2A.Collar
import P2A.TwoSidedLabels
import P2A.SoficPresentation
import P2A.WindowGraph

/-!
# Forward recoding on a path graph

A path-graph edge spans scan times s through s+d. Its last edge gives the
leftmost spatial input, at −s−d. A scan shift by −d before spatial reading
puts the output at its original site.
-/

namespace P2A.RecodedPresentation

open P2A.Core P2A.LabelCounts P2A.TwoSidedLabels

noncomputable section
attribute [local instance] P2A.Walks.walkEnum

universe u v w
variable {V : Type u} {E : Type v} {A : Type w}
  [Fintype V] [Fintype E] (G : Graph V E) (l : E → A)

/-- A window of named edges, read in increasing spatial order. -/
def reverseNames (d : ℕ) (q : Path G (d+1)) : Fin (1+d) → A :=
  fun k => l (word G id q ⟨d - k.val, Nat.lt_succ_of_le (Nat.sub_le d k.val)⟩)

/-- The whole input block, with its integer starting position. -/
theorem reverse_slide [DecidableEq V] (d : ℕ) (p : BiPath G) (s : ℤ) :
    reverseNames G l d ((WindowGraph.slide G d p).val s) =
      Collar.readBlock (1+d) (spatial G l p) (-s - d) := by
  funext k
  unfold reverseNames
  rw [WindowGraph.slide_name]
  change l (p.val (s + ((d - k.val : ℕ) : ℤ))) = l (p.val (-(-s - d + k.val)))
  have hk := k.isLt
  rw [show s + ((d - k.val : ℕ) : ℤ) = -(-s - d + k.val) by omega]

variable [Fintype A] (f : Rule A) (j : ℕ)

/-- Apply the j-step local rule once to the reversed window, at declared span. -/
def label (q : Path G (j*f.span+1)) : A :=
  Collar.recode f j 1 (reverseNames G l (j*f.span) q) 0

/-- With no update, even a zero-width vertex has a one-edge label window. -/
theorem label_zero (q : Path G (0*f.span+1)) :
    label G l f 0 q = l (WindowGraph.first G q) := by
  unfold label
  rw [Collar.recode_zero]
  unfold reverseNames WindowGraph.first
  apply congrArg l
  apply congrArg (word G id q)
  apply Fin.ext
  simp

variable [DecidableEq V]
local notation "D" => (j * f.span)
local notation "H" => (WindowGraph.graph G D)

/-- Without phase correction the spatial readout at i is the output at i−d. -/
theorem phase (p : BiPath G) :
    spatial H (label G l f j) (WindowGraph.slide G D p) =
      SoficPresentation.shift (-(D : ℤ)) (f.lineAt ⟨j⟩ (spatial G l p)) := by
  funext i
  change label G l f j ((WindowGraph.slide G D p).val (-i)) =
    f.lineAt ⟨j⟩ (spatial G l p) (i + -(D : ℤ))
  rw [label, reverse_slide, Collar.recode_readBlock]
  simp [Collar.readBlock, sub_eq_add_neg]

/-- Scan time −i now starts the original window at −i−d. -/
theorem aligned (p : BiPath G) :
    spatial H (label G l f j)
        (WindowGraph.shift H (-(D : ℤ)) (WindowGraph.slide G D p)) =
      f.lineAt ⟨j⟩ (spatial G l p) := by
  funext i
  change label G l f j ((WindowGraph.slide G D p).val (-i + -(D : ℤ))) = _
  rw [show -i + -(D : ℤ) = -(i + D) by omega]
  change spatial H (label G l f j) (WindowGraph.slide G D p) (i + D) = _
  rw [phase]
  simp [SoficPresentation.shift]

/-- Every path-graph path comes from an original path at the correct phase. -/
theorem recoded_subset :
    presented H (label G l f j) ⊆ f.lineAt ⟨j⟩ '' presented G l := by
  rintro _ ⟨x, rfl⟩
  let y := WindowGraph.shift H (D : ℤ) x
  let p := WindowGraph.project G D y
  refine ⟨spatial G l p, ⟨p, rfl⟩, ?_⟩
  rw [← aligned G l f j p]
  unfold p
  rw [WindowGraph.slide_project]
  apply congrArg (spatial H (label G l f j))
  apply Subtype.ext
  funext s
  change x.val (s + -(D : ℤ) + D) = x.val s
  rw [show s + -(D : ℤ) + D = s by omega]

/-- Every forward image is read on the translated sliding path. -/
theorem image_subset :
    f.lineAt ⟨j⟩ '' presented G l ⊆ presented H (label G l f j) := by
  rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
  exact ⟨_, aligned G l f j p⟩

/-- Exact equality on the two-sided spatial line, including j = 0. -/
theorem presented_eq :
    presented H (label G l f j) = f.lineAt ⟨j⟩ '' presented G l :=
  Set.Subset.antisymm (recoded_subset G l f j) (image_subset G l f j)

end
end P2A.RecodedPresentation
