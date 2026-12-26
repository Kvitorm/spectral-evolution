import P2A.TwoSidedLabels
import P2A.CollisionRay
import P2A.AmbiguityUnion

/-! Synchronized antecedents on internal two-sided paths of the pair graph. -/
namespace P2A.InternalAmbiguity
open P2A.Core P2A.TwoSidedLabels

universe u
variable {A : Type u} [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)

/-- A register moving to the left is the full right context of its
insertions. No initial condition is needed on a two-sided path. -/
theorem register (s : ℤ → f.Boundary t) (x y : Line A)
    (step : ∀ i : ℤ, (Iterate.scan f t ht).step (s (i+1)) (y (i+1)) = s i)
    (put : ∀ i : ℤ, (Iterate.rule f t ht).insert (s i) (y i) = x i)
    (i : ℤ) : s i = CollisionRay.ctx f t x i := by
  have coord (k : ℕ) (a : ℤ) (hk : k < f.span * t.val) :
      s a ⟨k, hk⟩ = x (a + k + 1) := by
    induction k generalizing a with
    | zero =>
      rw [← step a, Nat.cast_zero, add_zero]
      exact put (a+1)
    | succ k ih =>
      rw [← step a, Iterate.update]
      change s (a+1) ⟨k, by omega⟩ = _
      rw [ih (a+1) (by omega)]
      congr 1
      omega
  funext j
  exact coord j.val i j.isLt

variable [DecidableEq (f.Boundary t)] (D : Set (Pair (f.Boundary t)))
  [DecidablePred (· ∈ D)]
local notation "J" => (Graph.induced (Iterate.Q f t ht) D)
local notation "ins" => (fun e => InputLabels.input f t ht (Subtype.val e))
local notation "alt" => (fun e => CollisionRay.partner f t ht (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f t ht) (Subtype.val e))

/-- At spatial site i the source has scan index -i. Both tracks
start one site to the right and use the same spatial origin. -/
theorem source_windows (p : BiPath J) (i : ℤ) :
    ((J).src (p.val (-i))).val.val =
      (CollisionRay.ctx f t (spatial J ins p) i, CollisionRay.ctx f t (spatial J alt p) i) := by
  have adj (a : ℤ) : (J).dst (p.val (-(a+1))) = (J).src (p.val (-a)) := by
    rw [p.property, show -(a+1) + 1 = -a by omega]
  apply Prod.ext
  · exact register f t ht (fun a => ((J).src (p.val (-a))).val.val.1)
      (spatial J ins p) (spatial J outs p)
      (fun a => congrArg (fun v : D => v.val.val.1) (adj a)) (fun _ => rfl) i
  · exact register f t ht (fun a => ((J).src (p.val (-a))).val.val.2)
      (spatial J alt p) (spatial J outs p)
      (fun a => congrArg (fun v : D => v.val.val.2) (adj a)) (fun _ => rfl) i

/-- Every right window contains a disagreement, which can occur
at a different coordinate for different windows. -/
theorem separated (p : BiPath J) (i : ℤ) :
    CollisionRay.ctx f t (spatial J ins p) i ≠ CollisionRay.ctx f t (spatial J alt p) i := by
  have h := ((J).src (p.val (-i))).val.property
  rw [source_windows f t ht D p i] at h
  exact h

theorem distinct (p : BiPath J) : spatial J ins p ≠ spatial J alt p := by
  intro h
  exact separated f t ht D p 0 (congrArg (fun z => CollisionRay.ctx f t z 0) h)

theorem partner_forward (p : BiPath J) :
    f.lineAt t (spatial J alt p) = spatial J outs p := by
  funext i
  have h : ((J).src (p.val (-i))).val.val.2 =
      CollisionRay.ctx f t (spatial J alt p) i :=
    congrArg Prod.snd (source_windows f t ht D p i)
  rw [← Iterate.onLine f t ht]
  change (Iterate.rule f t ht).perm (CollisionRay.ctx f t (spatial J alt p) i)
    (spatial J alt p i) = spatial J outs p i
  rw [← h]
  exact (Iterate.recover f t ht _ _ _).mp rfl

theorem aligned (p : BiPath J) :
    spatial J ins p ≠ spatial J alt p ∧
    f.lineAt t (spatial J ins p) = spatial J outs p ∧
    f.lineAt t (spatial J alt p) = spatial J outs p :=
  ⟨distinct f t ht D p, path_forward f t ht D p, partner_forward f t ht D p⟩

theorem output_subset :
    presented J outs ⊆ AmbiguityUnion.ambiguous f t := by
  rintro _ ⟨p, rfl⟩
  exact ⟨spatial J ins p, spatial J alt p, aligned f t ht D p⟩

theorem input_subsets :
    presented J ins ⊆ f.lineAt t ⁻¹' AmbiguityUnion.ambiguous f t ∧
    presented J alt ⊆ f.lineAt t ⁻¹' AmbiguityUnion.ambiguous f t := by
  constructor
  · rintro _ ⟨p, rfl⟩
    exact output_subset f t ht D ⟨p, (path_forward f t ht D p).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact output_subset f t ht D ⟨p, (partner_forward f t ht D p).symm⟩

theorem partner_image :
    f.lineAt t '' presented J alt = presented J outs := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, (partner_forward f t ht D p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨spatial J alt p, ⟨p, rfl⟩, partner_forward f t ht D p⟩

/-- Both witnesses are retained with the very same presenting path. -/
theorem witnesses {y : Line A} (hy : y ∈ presented J outs) :
    ∃ x ∈ presented J ins, ∃ z ∈ presented J alt,
      x ≠ z ∧ f.lineAt t x = y ∧ f.lineAt t z = y ∧
      ∃ p : BiPath J, spatial J ins p = x ∧ spatial J alt p = z ∧ spatial J outs p = y := by
  obtain ⟨p, rfl⟩ := hy
  obtain ⟨hne, hx, hz⟩ := aligned f t ht D p
  exact ⟨_, ⟨p, rfl⟩, _, ⟨p, rfl⟩, hne, hx, hz, p, rfl, rfl, rfl⟩

end P2A.InternalAmbiguity
