import P2A.GapTransport
import P2A.CollisionPeripheral
import P2A.SampledMultiplicity
import P2A.ChainRate

/-! One critical row at each position, from all fixed-depth collision errors.
The height here is the stack critical-chain maximum. -/
namespace P2A.SingleGap

open P2A.Core P2A.Cascade P2A.CriticalLift P2A.CyclicLayer
open P2A.GapMaximum P2A.LiftChains
open P2A.CriticalSequence (c)
open P2A.RingTrace (collisionSeq)
open P2A.ChainRate (H)
open Filter Asymptotics
open scoped Classical

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- A single choice function for all horizons, empty if there is no witness. -/
noncomputable def selector (d i : ℕ) : Set (Pair (Stack f ⟨d⟩)) :=
  if h : ∃ D, Critical (machine f ⟨d⟩).pairGraph D ∧
      ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i then h.choose else ∅

variable (hR : 0 < P2A.CriticalSequence.R f) (one : c f 1 = 1)
  (small : ∀ t : ℕ, 1 ≤ t →
    (fun n : ℕ => (collisionSeq f ⟨t⟩ n : ℝ) -
      (t : ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => P2A.CriticalSequence.R f ^ n))

include hR one small

theorem counts (j : ℕ) (hj : 1 ≤ j) : c f j = 1 := by
  let k := max 2 j
  have hk : 2 ≤ k := le_max_left _ _
  have sm := small k (by omega)
  have sample := CollisionPeripheral.sampled f hR 1 k (by decide) hk (by
    rw [one_mul]
    exact sm)
  exact (SampledMultiplicity.critical_counts f hR (p := 1) (by decide) hk
    rfl sample j hj (by rw [one_mul]; exact le_max_right _ _)).trans one

/-- The quantified form required by GapTransport, with no horizon parameter
in the selector itself. -/
theorem rows (T : ℕ) :
    ∀ d : ℕ, 1 ≤ d → d ≤ T → ∀ i : ℕ, 1 ≤ i → i ≤ d →
      ∀ D, (Critical (machine f ⟨d⟩).pairGraph D ∧
        ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i) ↔ D = selector f d i := by
  intro d hd _ i hi hid
  let j : Layer ⟨d⟩ := ⟨d-i+1, by omega, by change d-i+1 ≤ d; omega⟩
  have card := (ConvexClient.counts f hR ⟨d⟩ hd j).1.trans
    (counts f hR one small j.val j.pos)
  obtain ⟨S, uniq⟩ := Fintype.card_eq_one_iff.mp card
  let P := fun D : Set (Pair (Stack f ⟨d⟩)) =>
    Critical (machine f ⟨d⟩).pairGraph D ∧ ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i
  have ex : ∃ D, P D := by
    obtain ⟨x, hx⟩ := LiftReach.scc_nonempty S.property.1.1
    refine ⟨S.val, S.property.1, x, hx, ?_⟩
    have eq := S.property.2 x hx
    change d - (first f ⟨d⟩ x).val = d-i+1 at eq
    omega
  have unique : ∀ D, P D → D = S.val := by
    rintro D ⟨crit, x, hx, eq⟩
    have same : ComponentSum.AtLevel (fun q => (layer f ⟨d⟩ q).val) j.val D := by
      intro y hy
      change (layer f ⟨d⟩ y).val = j.val
      rw [layer_component f ⟨d⟩ crit.1 hy hx]
      change d - (first f ⟨d⟩ x).val = d-i+1
      omega
    exact congrArg Subtype.val (uniq ⟨D, crit, same⟩)
  intro D
  unfold selector
  rw [dif_pos ex]
  exact ⟨fun h => (unique D h).trans (unique _ ex.choose_spec).symm,
    fun h => h.symm ▸ ex.choose_spec⟩

/-- Position independence and addition wherever the sum fits. -/
theorem gap_law (T : ℕ) :
    (∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ d → d ≤ T →
      (stackLink f (selector f) d i j ↔ j-i ∈ GapLaw.gaps (stackLink f (selector f)) T)) ∧
    (∀ a ∈ GapLaw.gaps (stackLink f (selector f)) T,
      ∀ b ∈ GapLaw.gaps (stackLink f (selector f)) T,
      a+b < T → a+b ∈ GapLaw.gaps (stackLink f (selector f)) T) :=
  GapTransport.gap_law f (selector f) T hR (rows f hR one small T)

/-- The finite formula computes H, bounds every chain and has a nonempty witness. -/
theorem attained (T t : ℕ) (ht : 1 ≤ t) (fit : t ≤ T) :
    let G := (machine f ⟨t⟩).pairGraph
    let F := GapLaw.gaps (stackLink f (selector f)) T
    let m := if h : F.Nonempty then 1 + (t-1)/F.min' h else 1
    H f t = m ∧ maximum G = m ∧ (∀ cs, Chain G cs → cs.length ≤ m) ∧
      ∃ cs, cs ≠ [] ∧ Chain G cs ∧ cs.length = m := by
  have sharp := GapTransport.attained f (selector f) T hR (rows f hR one small T) t ht fit
  exact ⟨(ChainRate.at_pos f t ht).trans sharp.1, sharp⟩

/-- A positive endpoint link at its minimal ambient depth. -/
def Gap (g : ℕ) : Prop :=
  1 ≤ g ∧ stackLink f (selector f) (g+1) 1 (g+1)

omit hR one small in
theorem truncation (T g : ℕ) :
    g ∈ GapLaw.gaps (stackLink f (selector f)) T ↔ g < T ∧ Gap f g :=
  GapLaw.mem_gap _ T g

theorem least_formula (d : ℕ) (hd : Gap f d) (least : ∀ g, Gap f g → d ≤ g)
    (t : ℕ) (ht : 1 ≤ t) : H f t = 1 + (t-1)/d := by
  let T := max t (d+1)
  let F := GapLaw.gaps (stackLink f (selector f)) T
  have mem : d ∈ F := (truncation f T d).mpr ⟨Nat.lt_of_succ_le (le_max_right t (d+1)), hd⟩
  have ne : F.Nonempty := ⟨d, mem⟩
  have eq : F.min' ne = d := le_antisymm (Finset.min'_le F d mem)
    (least _ ((truncation f T _).mp (Finset.min'_mem F ne)).2)
  have h := (attained f hR one small T t ht (le_max_left _ _)).1
  change H f t = (if h : F.Nonempty then 1 + (t-1)/F.min' h else 1) at h
  rwa [dif_pos ne, eq] at h

/-- Even before the first gap fits, the same positive divisor gives height one. -/
theorem dichotomy :
    ((∀ g, ¬ Gap f g) ∧ ∀ t : ℕ, 1 ≤ t → H f t = 1) ∨
    ∃ d, Gap f d ∧ (∀ g, Gap f g → d ≤ g) ∧
      (∀ t : ℕ, 1 ≤ t → H f t = 1 + (t-1)/d) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ d → H f t = 1) := by
  by_cases ex : ∃ g, Gap f g
  · let d := Nat.find ex
    have hd : Gap f d := Nat.find_spec ex
    have least : ∀ g, Gap f g → d ≤ g := fun _ hg => Nat.find_min' ex hg
    have law := least_formula f hR one small d hd least
    refine Or.inr ⟨d, hd, least, law, ?_⟩
    intro t ht before
    rw [law t ht, Nat.div_eq_of_lt (show t-1 < d by omega), Nat.add_zero]
  · refine Or.inl ⟨fun g hg => ex ⟨g, hg⟩, ?_⟩
    intro t ht
    have empty : ¬ (GapLaw.gaps (stackLink f (selector f)) t).Nonempty := by
      rintro ⟨g, hg⟩
      exact ex ⟨g, ((truncation f t g).mp hg).2⟩
    exact (attained f hR one small t t ht le_rfl).1.trans (dif_neg empty)

theorem step (d : ℕ) (hd : Gap f d) (least : ∀ g, Gap f g → d ≤ g)
    (t : ℕ) (ht : 1 ≤ t) : H f (t+d) = H f t + 1 := by
  have law := least_formula f hR one small d hd least
  rw [law (t+d) (by omega), law t ht, show t+d-1 = t-1+d by omega,
    Nat.add_div_right _ hd.1, Nat.add_assoc]

theorem add_gap (a b : ℕ) (ha : Gap f a) (hb : Gap f b) : Gap f (a+b) := by
  let T := a+b+1
  have ma := (truncation f T a).mpr ⟨by unfold T; omega, ha⟩
  have mb := (truncation f T b).mpr ⟨by unfold T; omega, hb⟩
  exact ((truncation f T _).mp
    ((gap_law f hR one small T).2 a ma b mb (Nat.lt_succ_self _))).2

end P2A.SingleGap
