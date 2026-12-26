import P2A.TypeLinks

/-! Transport at a chosen type window. A link is existential, whereas
testing a prescribed pair uses uniqueness from the constant count tail. -/
namespace P2A.TailThreshold

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open P2A.TypeLinks (Typed Link project retained project_row image_twice)
open P2A.CriticalSequence (c)
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ)

local notation "V" => Pair (Stack f t)
local notation "W" => Pair (Stack f r)
local notation "G" => Machine.pairGraph (machine f t)
section Projection
variable (h : i + r.val ≤ t.val)
local notation "S" => kept f t r i h
local notation "P" => IntervalLift.lift f t r i h

/-- Retain the full L-window of the class, not only its first difference. -/
theorem down (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (k : ℕ) (p : k+L ≤ r.val) (q : i+k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) {C : Set V} (hc : Typed f t L (i+k) q a C) :
    Typed f r L k p a (project f t r i h C) ∧
    CriticalOver P ((Subtype.val : S → V) ⁻¹' C) (project f t r i h C) := by
  obtain ⟨row, over⟩ := project_row f t r i h hp k (by omega) hc.1
  exact ⟨⟨row, (image_twice f t r i h ⟨L⟩ k p q C).trans hc.2⟩, over⟩

/-- Every critical lift restores both the prescribed type and the exact
projected class. No uniqueness of lifts is used here. -/
theorem up (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (k : ℕ) (p : k+L ≤ r.val) (q : i+k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) {D : Set W} (hd : Typed f r L k p a D)
    {U : Set S} (hu : CriticalOver P U D) :
    Typed f t L (i+k) q a (Subtype.val '' U) ∧
    project f t r i h (Subtype.val '' U) = D := by
  have hr : 0 < r.val := by omega
  have same := IntervalRadius.ambient_eq f t r i h hr
  have pos := (IntervalRadius.positive f t r i h hr hp).2.1
  have img : project f t r i h (Subtype.val '' U) = D := by
    unfold project
    rw [Set.preimage_image_eq _ Subtype.val_injective]
    exact (((critical_lift P pos).2.2.2.1 D hd.1.1).2.2.1 U hu).1
  refine ⟨⟨⟨((IntervalCritical.classes f t r i h same).symm ⟨U, hu.1⟩).property.1,
    ?_⟩, ?_⟩, img⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (GapTransport.first_offset f t r i h x).trans
      (congrArg (i + ·) (hd.1.2 _ (hu.2 x hx)))
  · rw [← image_twice f t r i h ⟨L⟩ k p q, img]
    exact hd.2

end Projection

/-- The existential Link test needs only a positive window and radius.
Separation of distinct critical lifts prevents endpoint collapse. -/
theorem links (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (g : ℕ) (fit : i+(L+g) ≤ t.val) (a d : StableTypes.family f ⟨L⟩ L) :
    Link f t L g i fit a d ↔ Link f ⟨L+g⟩ L g 0 (Nat.zero_add (L+g)).le a d := by
  let u : Depth := ⟨L+g⟩
  let cut := kept f t u i fit
  let lift := IntervalLift.lift f t u i fit
  let proj := project f t u i fit
  have size : u.val = L+g := rfl
  have ps : 0+L ≤ u.val := by omega
  have pt : g+L ≤ u.val := by omega
  have qs : i+0+L ≤ t.val := by omega
  have qt : i+g+L ≤ t.val := by omega
  constructor
  · rintro ⟨C, D, hc, hd, ne, x, hx, y, hy, path⟩
    obtain ⟨he, src⟩ := down f t u i fit L hp hl 0 ps qs a hc
    obtain ⟨hf, tgt⟩ := down f t u i fit L hp hl g pt qt d hd
    have subC : C ⊆ cut := retained f t u i fit 0 (by omega) hc.1
    have subD : D ⊆ cut := retained f t u i fit g (by omega) hd.1
    let U := (Subtype.val : cut → V) ⁻¹' C
    let Z := (Subtype.val : cut → V) ⁻¹' D
    have diff : U ≠ Z := by
      intro eq
      apply ne
      ext v
      by_cases hv : v ∈ cut
      · exact Set.ext_iff.mp eq ⟨v,hv⟩
      · exact iff_of_false (fun hC => hv (subC hC)) (fun hD => hv (subD hD))
    have internal : (restricted f t u i fit).reaches U Z :=
      ⟨⟨x, subC hx⟩, hx, ⟨y, subD hy⟩, hy,
        (IntervalReach.reach_iff f t u i fit _ _).mpr path⟩
    have distinct : proj C ≠ proj D := by
      intro eq
      have same : CriticalOver lift U (proj D) := by rw [← eq]; exact src
      exact CriticalLift.separate lift hf.1.1 same tgt diff internal
    exact ⟨proj C, proj D, he, by simpa only [Nat.zero_add] using hf, distinct,
      LiftReach.project_reaches lift src.2 tgt.2 internal⟩
  · rintro ⟨E, F, he, hf, ne, path⟩
    have short : Typed f u L g pt d F := by simpa only [Nat.zero_add] using hf
    obtain ⟨U, hu⟩ := CriticalLift.exists_over lift he.1.1
    obtain ⟨Z, hz, x, hx, y, hy, walk⟩ :=
      (CriticalLift.every_source lift he.1.1 short.1.1).mp path U hu
    obtain ⟨hc, ec⟩ := up f t u i fit L hp hl 0 ps qs a he hu
    obtain ⟨hd, ed⟩ := up f t u i fit L hp hl g pt qt d short hz
    refine ⟨_, _, hc, hd, fun eq => ne (ec.symm.trans ((congrArg proj eq).trans ed)),
      x.val, ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, ?_⟩
    exact (IntervalReach.reach_iff f t u i fit x y).mp walk

/-- Convert the layer coordinate in of_tail to a zero-based offset.
The chosen L need not be the first index of constant counts. -/
theorem type_unique (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (tail : ∀ n, L ≤ n → c f n = c f L) (k : ℕ) (p : k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) : ∃! C, Typed f t L k p a C := by
  let j : Layer t := ⟨t.val-k, by omega, Nat.sub_le _ _⟩
  have le : L ≤ j.val := by change L ≤ t.val-k; omega
  have pos : t.val - j.val = k := by change t.val - (t.val-k) = k; omega
  have corr := StableTypes.of_tail f t j ⟨L⟩ le hl hp tail
  obtain ⟨C, img, only⟩ := StableTypes.unique_ambient f t j ⟨L⟩ le corr a
  have align (m : ℕ) (fit : m+L ≤ t.val) (e : m = k) :
      project f t ⟨L⟩ m fit = project f t ⟨L⟩ k p := by
    subst m
    rfl
  have changeCut := align _ (StableTypes.fit t j ⟨L⟩ le) pos
  refine ⟨C.val, ⟨⟨C.property.1, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    exact ((StableTypes.layer_iff f t j x).mp (C.property.2 x hx)).trans pos
  · exact (congrFun changeCut C.val).symm.trans img
  · intro D hd
    have member : D ∈ StableTypes.family f t j.val :=
      ⟨hd.1.1, fun x hx => (StableTypes.layer_iff f t j x).mpr
        ((hd.1.2 x hx).trans pos.symm)⟩
    exact congrArg Subtype.val (only ⟨D, member⟩ ((congrFun changeCut D).trans hd.2))

/-- Distinctness concerns the physical classes. At zero gap it reduces
to distinctness of types, and at positive gap the types may coincide. -/
theorem distinct (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (tail : ∀ n, L ≤ n → c f n = c f L)
    (g : ℕ) (p : i+L ≤ t.val) (q : i+g+L ≤ t.val)
    (a d : StableTypes.family f ⟨L⟩ L) {C D : Set V}
    (hc : Typed f t L i p a C) (hd : Typed f t L (i+g) q d D) :
    C ≠ D ↔ g ≠ 0 ∨ a ≠ d := by
  constructor
  · intro ne
    by_cases hg : g = 0
    · subst g
      right
      rintro rfl
      exact ne ((type_unique f t L hp hl tail i p a).unique hc hd)
    · exact Or.inl hg
  · intro sep eq
    subst D
    obtain ⟨x, hx⟩ := LiftReach.scc_nonempty hc.1.1.1
    have row := (hc.1.2 x hx).symm.trans (hd.1.2 x hx)
    have zero : g = 0 := by omega
    subst g
    exact (sep.resolve_left (fun h => h rfl)) (Subtype.ext (hc.2.symm.trans hd.2))

/-- Test the original existential predicate on the two supplied classes. -/
theorem specified (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (tail : ∀ n, L ≤ n → c f n = c f L)
    (g : ℕ) (fit : i+(L+g) ≤ t.val) (a d : StableTypes.family f ⟨L⟩ L)
    {C D : Set V} (hc : Typed f t L i (by omega) a C)
    (hd : Typed f t L (i+g) (by omega) d D) :
    Link f t L g i fit a d ↔ C ≠ D ∧ (G).reaches C D := by
  constructor
  · rintro ⟨X, Y, hx, hy, ne, path⟩
    have sx := (type_unique f t L hp hl tail i (by omega) a).unique hx hc
    have sy := (type_unique f t L hp hl tail (i+g) (by omega) d).unique hy hd
    subst X
    subst Y
    exact ⟨ne, path⟩
  · exact fun h => ⟨C, D, hc, hd, h⟩

theorem link_test (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (tail : ∀ n, L ≤ n → c f n = c f L)
    (g : ℕ) (fit : i+(L+g) ≤ t.val) (a d : StableTypes.family f ⟨L⟩ L)
    {C D : Set V} (hc : Typed f t L i (by omega) a C)
    (hd : Typed f t L (i+g) (by omega) d D) :
    Link f t L g i fit a d ↔ (g ≠ 0 ∨ a ≠ d) ∧ (G).reaches C D :=
  (specified f t i L hp hl tail g fit a d hc hd).trans
    (and_congr_left (fun _ => distinct f t i L hp hl tail g (by omega) (by omega) a d hc hd))

/-- Both placements use precisely the same types at L. -/
theorem independent (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (g : ℕ) (fit : i+(L+g) ≤ t.val) (j : ℕ) (other : j+(L+g) ≤ r.val)
    (a d : StableTypes.family f ⟨L⟩ L) :
    Link f t L g i fit a d ↔ Link f r L g j other a d :=
  (links f t i L hp hl g fit a d).trans (links f r j L hp hl g other a d).symm

theorem placed (L : ℕ) (hp : 0 < CriticalSequence.R f) (hl : 0 < L)
    (tail : ∀ n, L ≤ n → c f n = c f L)
    (g : ℕ) (fit : i+(L+g) ≤ t.val) (j : ℕ) (other : j+(L+g) ≤ r.val)
    (a d : StableTypes.family f ⟨L⟩ L) {C D : Set V} {E F : Set W}
    (hc : Typed f t L i (by omega) a C) (hd : Typed f t L (i+g) (by omega) d D)
    (he : Typed f r L j (by omega) a E) (hf : Typed f r L (j+g) (by omega) d F) :
    (C ≠ D ∧ (G).reaches C D) ↔ (E ≠ F ∧ (machine f r).pairGraph.reaches E F) :=
  (specified f t i L hp hl tail g fit a d hc hd).symm.trans
    ((independent f t r i L hp hl g fit j other a d).trans
      (specified f r j L hp hl tail g other a d he hf))

/-- Every later threshold has its own fixed type family. No transport
between type families at different window lengths is asserted. -/
theorem shifted (hp : 0 < CriticalSequence.R f) (L₀ : ℕ) (h₀ : 0 < L₀)
    (tail : ∀ n, L₀ ≤ n → c f n = c f L₀) (s : ℕ) :
    let L := L₀+s
    (∀ n, L ≤ n → c f n = c f L) ∧
    (∀ (t : Depth) (k : ℕ) (p : k+L ≤ t.val) (a : StableTypes.family f ⟨L⟩ L),
      ∃! C, Typed f t L k p a C) ∧
    (∀ (t : Depth) (i g : ℕ) (fit : i+(L+g) ≤ t.val) (a d : StableTypes.family f ⟨L⟩ L),
      Link f t L g i fit a d ↔ Link f ⟨L+g⟩ L g 0 (Nat.zero_add (L+g)).le a d) ∧
    (∀ (t r : Depth) (i j g : ℕ) (fit : i+(L+g) ≤ t.val) (other : j+(L+g) ≤ r.val)
      (a d : StableTypes.family f ⟨L⟩ L), Link f t L g i fit a d ↔ Link f r L g j other a d) := by
  have pos : 0 < L₀+s := by omega
  have flat : ∀ n, L₀+s ≤ n → c f n = c f (L₀+s) :=
    fun n hn => (tail n (by omega)).trans (tail (L₀+s) (by omega)).symm
  exact ⟨flat, fun t => type_unique f t (L₀+s) hp pos flat,
    fun t i => links f t i (L₀+s) hp pos,
    fun t r i j g fit other => independent f t r i (L₀+s) hp pos g fit j other⟩

end P2A.TailThreshold
