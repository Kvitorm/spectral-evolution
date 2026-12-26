import P2A.GapMaximum
import P2A.IntervalCritical
import P2A.IntervalRadius
import P2A.ConvexClient

/-! Transport of critical links between first-difference intervals. -/
namespace P2A.GapTransport

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open P2A.CyclicLayer P2A.GapMaximum P2A.LiftChains
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The projected first difference has the offset removed. Both indices
are zero-based. Membership already forces the interval to be nonempty. -/
theorem first_offset (t r : Depth) (a : ℕ) (h : a + r.val ≤ t.val)
    (x : kept f t r a h) :
    (first f t x.val).val = a + (first f r ((lift f t r a h).vertex x)).val := by
  let y := (lift f t r a h).vertex x
  let j := first f t x.val
  let k := first f r y
  have lo : a ≤ j.val := ((ConvexClient.mem_interval f t r a h x.val).mp x.property).1
  have hi : j.val < a + r.val := ((ConvexClient.mem_interval f t r a h x.val).mp x.property).2
  change j.val = a + k.val
  apply Nat.le_antisymm
  · by_contra bad
    have pre := (prefix_iff f t x.val j.val).mpr le_rfl
    apply first_diff f r y
    exact pre (index t r a h k) (by change a + k.val < j.val; omega)
  · by_contra bad
    let m : Fin r.val := ⟨j.val - a, by omega⟩
    have pre := (prefix_iff f r y k.val).mpr le_rfl
    have eq := pre m (by change j.val - a < k.val; omega)
    change x.val.val.1 (index t r a h m) = x.val.val.2 (index t r a h m) at eq
    have e : index t r a h m = j := Fin.ext (Nat.add_sub_of_le lo)
    rw [e] at eq
    exact first_diff f t x.val eq

variable (C : ∀ d : ℕ, ℕ → Set (Pair (Stack f ⟨d⟩))) (T : ℕ)
  (hp : 0 < rho (P2A.Iterate.Q f ⟨1⟩ (by decide)))
  (rows : ∀ d : ℕ, 1 ≤ d → d ≤ T → ∀ i : ℕ, 1 ≤ i → i ≤ d →
    ∀ D, (Critical (machine f ⟨d⟩).pairGraph D ∧
      ∃ x ∈ D, (first f ⟨d⟩ x).val + 1 = i) ↔ D = C d i)

include hp rows

/-- For short row k the unique critical lift is the restriction of the
selected ambient class at row a+k. The selector uses one-based positions. -/
theorem selected (t s : Depth) (a : ℕ) (h : a + s.val ≤ t.val) (hd : t.val ≤ T)
    (k : ℕ) (hk : 1 ≤ k) (kr : k ≤ s.val)
    (D : Set (kept f t s a h)) :
    CriticalOver (lift f t s a h) D (C s.val k) ↔
      D = Subtype.val ⁻¹' C t.val (a+k) := by
  let L := lift f t s a h
  have hr : 0 < s.val := by omega
  have same := IntervalRadius.ambient_eq f t s a h hr
  have pos := (IntervalRadius.positive f t s a h hr hp).2.1
  obtain ⟨hc, y, hy, ey⟩ :=
    (rows s.val hr (by omega) k hk kr (C s.val k)).mpr rfl
  have identify (U : Set (kept f t s a h)) (hu : CriticalOver L U (C s.val k)) :
      U = Subtype.val ⁻¹' C t.val (a+k) := by
    have amb : Critical (machine f t).pairGraph (Subtype.val '' U) :=
      ((IntervalCritical.classes f t s a h same).symm ⟨U, hu.1⟩).property.1
    obtain ⟨x, hx, e⟩ := (show y ∈ L.vertex '' U from
      (onto_closed L hc hu).1.symm ▸ hy)
    have shift := first_offset f t s a h x
    change (first f t x.val).val = a + (first f s (L.vertex x)).val at shift
    rw [e] at shift
    change (first f s y).val + 1 = k at ey
    have img : Subtype.val '' U = C t.val (a+k) :=
      (rows t.val (by omega) hd (a+k) (by omega) (by omega) _).mp
        ⟨amb, x.val, ⟨x, hx, rfl⟩, by change (first f t x.val).val + 1 = a+k; omega⟩
    rw [← img]
    ext z
    constructor
    · exact fun hz => ⟨z, hz, rfl⟩
    · rintro ⟨w, hw, he⟩
      exact (Subtype.ext he : w = z) ▸ hw
  refine ⟨identify D, ?_⟩
  intro eq
  obtain ⟨U, hu⟩ := ((critical_lift L pos).2.2.2.1 (C s.val k) hc).1
  have du : D = U := eq.trans (identify U hu).symm
  exact du.symm ▸ hu

/-- Between any two selected positions inside a fitting interval, reach
is exactly reach at the corresponding short positions. -/
theorem interval_link (t s : Depth) (a : ℕ) (h : a + s.val ≤ t.val) (hd : t.val ≤ T)
    (k l : ℕ) (hk : 1 ≤ k) (kr : k ≤ s.val) (hl : 1 ≤ l) (lr : l ≤ s.val) :
    stackLink f C t.val (a+k) (a+l) ↔ stackLink f C s.val k l := by
  let L := lift f t s a h
  let S := kept f t s a h
  let U (m : ℕ) : Set S := Subtype.val ⁻¹' C t.val (a+m)
  have hr : 0 < s.val := by omega
  have same := IntervalRadius.ambient_eq f t s a h hr
  have retained (m : ℕ) (hm : 1 ≤ m) (mr : m ≤ s.val) :
      Critical (machine f t).pairGraph (C t.val (a+m)) ∧
        ∃ x ∈ C t.val (a+m), x ∈ S := by
    obtain ⟨hc, x, hx, ex⟩ :=
      (rows t.val (by omega) hd (a+m) (by omega) (by omega) (C t.val (a+m))).mpr rfl
    refine ⟨hc, x, hx, (ConvexClient.mem_interval f t s a h x).mpr ?_⟩
    change (first f t x).val + 1 = a+m at ex
    change a ≤ (first f t x).val ∧ (first f t x).val < a + s.val
    omega
  have restrictStep : stackLink f C t.val (a+k) (a+l) ↔
      (restricted f t s a h).reaches (U k) (U l) :=
    IntervalCritical.classes_reaches f t s a h same
      ⟨C t.val (a+k), retained k hk kr⟩ ⟨C t.val (a+l), retained l hl lr⟩
  have src : CriticalOver L (U k) (C s.val k) :=
    (selected f C T hp rows t s a h hd k hk kr (U k)).mpr rfl
  have dst : CriticalOver L (U l) (C s.val l) :=
    (selected f C T hp rows t s a h hd l hl lr (U l)).mpr rfl
  have ck := ((rows s.val hr (by omega) k hk kr (C s.val k)).mpr rfl).1
  have cl := ((rows s.val hr (by omega) l hl lr (C s.val l)).mpr rfl).1
  refine restrictStep.trans ⟨LiftReach.project_reaches L src.2 dst.2, ?_⟩
  intro step
  obtain ⟨D, overD, reach⟩ := (every_source L ck cl).mp step (U k) src
  have eq : D = U l := (selected f C T hp rows t s a h hd l hl lr D).mp overD
  exact eq ▸ reach

/-- Cut exactly the interval from i to j, including both endpoints. -/
theorem normalize (d i j : ℕ) (hi : 1 ≤ i) (ij : i < j) (jd : j ≤ d) (hd : d ≤ T) :
    stackLink f C d i j ↔ stackLink f C (j-i+1) 1 (j-i+1) := by
  have e := interval_link f C T hp rows ⟨d⟩ ⟨j-i+1⟩ (i-1) (show i-1+(j-i+1) ≤ d by omega) hd
    1 (j-i+1) le_rfl (show 1 ≤ j-i+1 by omega) (by omega) le_rfl
  rwa [show i-1+1 = i by omega, show i-1+(j-i+1) = j by omega] at e

open scoped Classical

/-- A single horizon set describes all forward links and is closed under
sums that still fit in the horizon. -/
theorem gap_law :
    (∀ d i j : ℕ, 1 ≤ i → i < j → j ≤ d → d ≤ T →
      (stackLink f C d i j ↔ j-i ∈ GapLaw.gaps (stackLink f C) T)) ∧
    (∀ a ∈ GapLaw.gaps (stackLink f C) T, ∀ b ∈ GapLaw.gaps (stackLink f C) T,
      a+b < T → a+b ∈ GapLaw.gaps (stackLink f C) T) := by
  have norm := normalize f C T hp rows
  refine ⟨fun _ _ _ hi ij jd hd => GapLaw.link _ T norm hi ij jd hd,
    GapLaw.closed _ T norm ?_⟩
  intro d i j k hi ij jk kd hd p q
  have mid := (rows d (by omega) hd j (by omega) (by omega) (C d j)).mpr rfl
  exact LiftChains.connect mid.1.1 p q

/-- Sharp maximum, including an actual nonempty maximizing chain.
An empty horizon gap set gives one at every positive depth in range. -/
theorem attained (d : ℕ) (hd : 1 ≤ d) (fit : d ≤ T) :
    let G := (machine f ⟨d⟩).pairGraph
    let m := if h : (GapLaw.gaps (stackLink f C) T).Nonempty then
      1 + (d-1)/(GapLaw.gaps (stackLink f C) T).min' h else 1
    maximum G = m ∧ (∀ cs, Chain G cs → cs.length ≤ m) ∧
      ∃ cs, cs ≠ [] ∧ Chain G cs ∧ cs.length = m :=
  (stack_maximum f C T rows (normalize f C T hp rows) d hd fit).2

end P2A.GapTransport
