import P2A.IntervalCritical
import P2A.IntervalRadius
import P2A.LiftChains

/-!
# Critical chains in a nonempty first-difference interval

A marked ambient component need only meet the interval. Its entire
class then stays inside. Length counts ordered, distinct components,
with no requirement that consecutive components be adjacent.
-/

namespace P2A.IntervalChains

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open P2A.LiftChains
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ) (h : i + r.val ≤ t.val)

local notation "V" => Pair (Stack f t)
local notation "S" => kept f t r i h
local notation "G" => Machine.pairGraph (machine f t)
local notation "I" => restricted f t r i h

/-- Move a list through an equivalence on the allowed elements.
The last clause tracks the preimage of every output element. -/
theorem transport {X Y : Type*} {P : X → Prop} {Q : Y → Prop}
    {R : X → X → Prop} {T : Y → Y → Prop}
    (e : Subtype P ≃ Subtype Q)
    (step : ∀ a b : Subtype P, R a.val b.val → T (e a).val (e b).val)
    (xs : List X) (ok : ∀ x ∈ xs, P x) (nd : xs.Nodup) (pw : xs.Pairwise R) :
    ∃ ys : List Y, (∀ y ∈ ys, Q y) ∧ ys.Nodup ∧ ys.Pairwise T ∧
      ys.length = xs.length ∧ ∀ y ∈ ys, ∃ a : Subtype P, a.val ∈ xs ∧ (e a).val = y := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨hx, tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨front, pairs⟩ := List.pairwise_cons.mp pw
    obtain ⟨ys, good, uniq, order, len, back⟩ := ih tail distinct pairs
    let a : Subtype P := ⟨x, hx⟩
    refine ⟨(e a).val :: ys, List.forall_mem_cons.mpr ⟨(e a).property, good⟩,
      List.nodup_cons.mpr ⟨?_, uniq⟩, List.pairwise_cons.mpr ⟨?_, order⟩,
      by simp [len], ?_⟩
    · intro mem
      obtain ⟨b, hb, eq⟩ := back _ mem
      have ba : b = a := e.injective (Subtype.ext eq)
      rw [ba] at hb
      exact fresh hb
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := back y hy
      exact step a b (front _ hb)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨b, hb, eq⟩ := back y hy
        exact ⟨b, List.mem_cons_of_mem _ hb, eq⟩

/-- Ambient attainment with every listed class meeting the interval. -/
def Retained (k : ℕ) : Prop :=
  ∃ cs : List (Set V), Chain G cs ∧
    (∀ C ∈ cs, ∃ x ∈ C, x ∈ S) ∧ cs.length = k

/-- No positivity assumption on the radius. The interval length is positive. -/
theorem retained_iff (hr : 0 < r.val) (k : ℕ) :
    Retained f t r i h k ↔ Attains I k := by
  have same : rho G = rho I := IntervalRadius.ambient_eq f t r i h hr
  let e := IntervalCritical.classes f t r i h same
  have rel := IntervalCritical.classes_reaches f t r i h same
  constructor
  · rintro ⟨cs, ⟨crit, nd, pw⟩, meets, len⟩
    obtain ⟨ds, good, uniq, order, eq, _⟩ :=
      transport (R := (G).reaches) (T := (I).reaches) e
        (fun a b => (rel a b).mp) cs (fun c hc => ⟨crit c hc, meets c hc⟩) nd pw
    exact ⟨ds, ⟨good, uniq, order⟩, eq.trans len⟩
  · rintro ⟨ds, ⟨crit, nd, pw⟩, len⟩
    have inv : ∀ a b : {D : Set S // Critical I D}, (I).reaches a.val b.val →
        (G).reaches (e.symm a).val (e.symm b).val := by
      intro a b path
      apply (rel (e.symm a) (e.symm b)).mpr
      change (I).reaches (e (e.symm a)).val (e (e.symm b)).val
      simpa only [Equiv.apply_symm_apply] using path
    obtain ⟨cs, good, uniq, order, eq, _⟩ :=
      transport (R := (I).reaches) (T := (G).reaches) e.symm inv ds crit nd pw
    exact ⟨cs, ⟨fun c hc => (good c hc).1, uniq, order⟩,
      fun c hc => (good c hc).2, eq.trans len⟩

theorem retained_le {k : ℕ} (hk : Retained f t r i h k) :
    k ≤ LiftChains.maximum G := by
  obtain ⟨cs, chain, _, rfl⟩ := hk
  exact le_maximum chain

theorem restricted_le (hr : 0 < r.val) :
    LiftChains.maximum I ≤ LiftChains.maximum G :=
  retained_le f t r i h ((retained_iff f t r i h hr _).mpr (maximum_attained I))

end P2A.IntervalChains
