import P2A.StableTypes
import P2A.GapTransport

/-!
# Stable links at arbitrary placements

Rows below are numbered from zero. A type is a top critical component of
the stack of depth L, and is detected by its entire projected vertex set.
-/

namespace P2A.TypeLinks

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ) (h : i + r.val ≤ t.val)

local notation "V" => Pair (Stack f t)
local notation "W" => Pair (Stack f r)
local notation "S" => kept f t r i h
local notation "G" => Machine.pairGraph (machine f t)
local notation "B" => Machine.pairGraph (machine f r)
local notation "I" => restricted f t r i h
local notation "P" => IntervalLift.lift f t r i h

/-- A whole critical component whose first difference is at row k. -/
def AtRow (k : ℕ) (C : Set V) : Prop :=
  Critical G C ∧ ∀ x ∈ C, (CyclicLayer.first f t x).val = k

/-- Project after retaining the vertices in the given interval. -/
def project (C : Set V) : Set W :=
  (P).vertex '' ((Subtype.val : S → V) ⁻¹' C)

theorem retained (k : ℕ) (hk : k < r.val) {C : Set V}
    (hc : AtRow f t (i+k) C) : C ⊆ S := by
  intro x hx
  apply (ConvexClient.mem_interval f t r i h x).mpr
  rw [hc.2 x hx]
  omega

/-- Projection is onto a critical component at the translated row.
The restriction of the original component is a critical lift over it. -/
theorem project_row (hp : 0 < CriticalSequence.R f) (k : ℕ) (hk : k < r.val)
    {C : Set V} (hc : AtRow f t (i+k) C) :
    AtRow f r k (project f t r i h C) ∧
    CriticalOver P ((Subtype.val : S → V) ⁻¹' C) (project f t r i h C) := by
  have hr : 0 < r.val := by omega
  have same := IntervalRadius.ambient_eq f t r i h hr
  have pos := (IntervalRadius.positive f t r i h hr hp).2.1
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc.1.1
  have crit : Critical I ((Subtype.val : S → V) ⁻¹' C) :=
    (IntervalCritical.classes f t r i h same
      ⟨C,hc.1,x,hx,retained f t r i h k hk hc hx⟩).property
  have law := CriticalLift.critical_lift P pos
  obtain ⟨D,hd,over⟩ := law.2.2.1 _ crit
  have img : project f t r i h C = D := ((law.2.2.2.1 D hd).2.2.1 _ over).1
  refine ⟨⟨img.symm ▸ hd, ?_⟩, ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact Nat.add_left_cancel ((GapTransport.first_offset f t r i h y).symm.trans
      (hc.2 y.val hy))
  · rw [img]
    exact over

omit [DecidableEq A] in
/-- Two successive cuts read exactly the same stack coordinates as one. -/
theorem cut_twice (w : Depth) (k : ℕ) (p : k + w.val ≤ r.val)
    (q : i+k+w.val ≤ t.val) (x : Stack f t) :
    cut f r w k p (cut f t r i h x) = cut f t w (i+k) q x := by
  funext j
  change x (IntervalLift.index t r i h (IntervalLift.index r w k p j)) =
    x (IntervalLift.index t w (i+k) q j)
  apply congrArg x
  apply Fin.ext
  exact (Nat.add_assoc i k j.val).symm

/-- The retained ordered pair agrees, including its distinctness witness. -/
theorem vertex_twice (w : Depth) (k : ℕ) (p : k + w.val ≤ r.val)
    (q : i+k+w.val ≤ t.val) (x : S)
    (inner : (P).vertex x ∈ kept f r w k p) (direct : x.val ∈ kept f t w (i+k) q) :
    (IntervalLift.lift f r w k p).vertex ⟨(P).vertex x,inner⟩ =
      (IntervalLift.lift f t w (i+k) q).vertex ⟨x.val,direct⟩ := by
  apply Subtype.ext
  exact Prod.ext (cut_twice f t r i h w k p q x.val.val.1)
    (cut_twice f t r i h w k p q x.val.val.2)

/-- Projecting sets composes, even before assuming criticality. -/
theorem image_twice (w : Depth) (k : ℕ) (p : k + w.val ≤ r.val)
    (q : i+k+w.val ≤ t.val) (C : Set V) :
    project f r w k p (project f t r i h C) = project f t w (i+k) q C := by
  ext z
  constructor
  · rintro ⟨⟨y,hy⟩,mem,rfl⟩
    change y ∈ project f t r i h C at mem
    obtain ⟨x,hx,rfl⟩ := mem
    have inner := (ConvexClient.mem_interval f r w k p _).mp hy
    have direct : x.val ∈ kept f t w (i+k) q := by
      apply (ConvexClient.mem_interval f t w (i+k) q _).mpr
      rw [GapTransport.first_offset f t r i h x]
      omega
    exact ⟨⟨x.val,direct⟩,hx,(vertex_twice f t r i h w k p q x hy direct).symm⟩
  · rintro ⟨⟨x,hx⟩,mem,rfl⟩
    have direct := (ConvexClient.mem_interval f t w (i+k) q x).mp hx
    have keep : x ∈ S := (ConvexClient.mem_interval f t r i h x).mpr (by omega)
    let u : S := ⟨x,keep⟩
    have inner : (P).vertex u ∈ kept f r w k p := by
      apply (ConvexClient.mem_interval f r w k p _).mpr
      have off := GapTransport.first_offset f t r i h u
      change (CyclicLayer.first f t x).val =
        i + (CyclicLayer.first f r ((P).vertex u)).val at off
      omega
    exact ⟨⟨(P).vertex u,inner⟩,⟨u,mem,rfl⟩,vertex_twice f t r i h w k p q u inner hx⟩

/-- The row and the entire type projection specify an ambient class. -/
def Typed (L k : ℕ) (p : k+L ≤ t.val) (a : StableTypes.family f ⟨L⟩ L)
    (C : Set V) : Prop :=
  AtRow f t k C ∧ project f t ⟨L⟩ k p C = a.val

/-- Translate the layer interface to the actual first-difference row. -/
theorem type_unique (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (k : ℕ) (p : k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) : ∃! C, Typed f t L k p a C := by
  have hl : 0 < L := st.1.1
  let j : Layer t := ⟨t.val-k,by omega,Nat.sub_le _ _⟩
  have le : L ≤ j.val := by change L ≤ t.val-k; omega
  have pos : t.val - j.val = k := by change t.val - (t.val-k) = k; omega
  have tail : ∀ n, L ≤ n → CriticalSequence.c f n = CriticalSequence.c f L :=
    fun n hn => (st.1.2.2.1 n hn).trans (st.1.2.2.1 L le_rfl).symm
  have corr := StableTypes.of_tail f t j ⟨L⟩ le hl hp tail
  have swap (m : ℕ) (hm : m+L ≤ t.val) (eq : m = k) (C : Set V) :
      project f t ⟨L⟩ m hm C = project f t ⟨L⟩ k p C := by
    subst m
    rfl
  have changeRow := swap _ (StableTypes.fit t j ⟨L⟩ le) pos
  obtain ⟨C,image,uniq⟩ := StableTypes.unique_ambient f t j ⟨L⟩ le corr a
  refine ⟨C.val, ⟨⟨C.property.1, ?_⟩, (changeRow C.val).symm.trans image⟩, ?_⟩
  · exact fun x hx => ((StableTypes.layer_iff f t j x).mp (C.property.2 x hx)).trans pos
  · intro D hd
    let d : StableTypes.family f t j.val :=
      ⟨D, hd.1.1, fun x hx => (StableTypes.layer_iff f t j x).mpr
        ((hd.1.2 x hx).trans pos.symm)⟩
    exact congrArg Subtype.val (uniq d ((changeRow D).trans hd.2))

/-- Type is invariant under projection provided the whole type window fits. -/
theorem project_type (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (k : ℕ) (p : k+L ≤ r.val) (q : i+k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) {C : Set V} (hc : Typed f t L (i+k) q a C) :
    Typed f r L k p a (project f t r i h C) := by
  have hl : 0 < L := st.1.1
  exact ⟨(project_row f t r i h hp k (by omega) hc.1).1,
    (image_twice f t r i h ⟨L⟩ k p q C).trans hc.2⟩

/-- A critical lift of a typed short class recovers the same type upstairs. -/
theorem lift_type (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (k : ℕ) (p : k+L ≤ r.val) (q : i+k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) {D : Set W} (hd : Typed f r L k p a D)
    {U : Set S} (hu : CriticalOver P U D) :
    Typed f t L (i+k) q a (Subtype.val '' U) := by
  have hl : 0 < L := st.1.1
  have hr : 0 < r.val := by omega
  have same := IntervalRadius.ambient_eq f t r i h hr
  have pos := (IntervalRadius.positive f t r i h hr hp).2.1
  have ambient : Critical G (Subtype.val '' U) :=
    ((IntervalCritical.classes f t r i h same).symm ⟨U,hu.1⟩).property.1
  have img := (((CriticalLift.critical_lift P pos).2.2.2.1 D hd.1.1).2.2.1 U hu).1
  have back : (Subtype.val : S → V) ⁻¹' (Subtype.val '' U) = U := by
    ext y
    constructor
    · rintro ⟨x,hx,eq⟩
      exact (Subtype.ext eq : x = y) ▸ hx
    · intro hy
      exact ⟨y,hy,rfl⟩
  have proj : project f t r i h (Subtype.val '' U) = D := by
    unfold project
    rw [back]
    exact img
  refine ⟨⟨ambient, ?_⟩, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (GapTransport.first_offset f t r i h x).trans
      (congrArg (i + ·) (hd.1.2 _ (hu.2 x hx)))
  · rw [← image_twice f t r i h ⟨L⟩ k p q, proj]
    exact hd.2

/-- The unique critical lift is exactly the retained ambient class.
No position or type hypothesis is imposed on the candidate lift U. -/
theorem fibre (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (k : ℕ) (p : k+L ≤ r.val) (q : i+k+L ≤ t.val)
    (a : StableTypes.family f ⟨L⟩ L) {C : Set V} {D : Set W}
    (hc : Typed f t L (i+k) q a C) (hd : Typed f r L k p a D) :
    ∀ U : Set S, CriticalOver P U D ↔ U = (Subtype.val : S → V) ⁻¹' C := by
  intro U
  constructor
  · intro hu
    have lifted := lift_type f t r i h L b hp st k p q a hd hu
    have eq := (type_unique f t L b hp st (i+k) q a).unique lifted hc
    rw [← eq]
    ext y
    constructor
    · intro hy
      exact ⟨y,hy,rfl⟩
    · rintro ⟨x,hx,e⟩
      exact (Subtype.ext e : x = y) ▸ hx
  · intro eq
    have hl : 0 < L := st.1.1
    have img := (type_unique f r L b hp st k p a).unique
      (project_type f t r i h L b hp st k p q a hc) hd
    rw [eq, ← img]
    exact (project_row f t r i h hp k (by omega) hc.1).2

include h in
/-- Transport reach for two typed rows. The proof also covers equal rows. -/
theorem reach (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b)
    (k m : ℕ) (pk : k+L ≤ r.val) (pm : m+L ≤ r.val)
    (qk : i+k+L ≤ t.val) (qm : i+m+L ≤ t.val)
    (a d : StableTypes.family f ⟨L⟩ L) {C D : Set V} {E F : Set W}
    (hc : Typed f t L (i+k) qk a C) (hd : Typed f t L (i+m) qm d D)
    (he : Typed f r L k pk a E) (hf : Typed f r L m pm d F) :
    (G).reaches C D ↔ (B).reaches E F := by
  have hl : 0 < L := st.1.1
  have same := IntervalRadius.ambient_eq f t r i h (by omega)
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc.1.1.1
  obtain ⟨y,hy⟩ := LiftReach.scc_nonempty hd.1.1.1
  have inside : (G).reaches C D ↔
      (I).reaches ((Subtype.val : S → V) ⁻¹' C) ((Subtype.val : S → V) ⁻¹' D) :=
    IntervalCritical.classes_reaches f t r i h same
      ⟨C,hc.1.1,x,hx,retained f t r i h k (by omega) hc.1 hx⟩
      ⟨D,hd.1.1,y,hy,retained f t r i h m (by omega) hd.1 hy⟩
  have src := fibre f t r i h L b hp st k pk qk a hc he
  have tgt := fibre f t r i h L b hp st m pm qm d hd hf
  rw [inside, CriticalLift.every_source P he.1.1 hf.1.1]
  constructor
  · intro path U hu
    rw [(src U).mp hu]
    exact ⟨_,(tgt _).mpr rfl,path⟩
  · intro paths
    obtain ⟨Z,hz,path⟩ := paths _ ((src _).mpr rfl)
    rw [(tgt Z).mp hz] at path
    exact path

/-- The sole excluded diagonal is equal types at gap zero. -/
theorem distinct (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (g : ℕ) (p : i+L ≤ t.val) (q : i+g+L ≤ t.val)
    (a d : StableTypes.family f ⟨L⟩ L) {C D : Set V}
    (hc : Typed f t L i p a C) (hd : Typed f t L (i+g) q d D) :
    C ≠ D ↔ g ≠ 0 ∨ a ≠ d := by
  constructor
  · intro ne
    by_cases z : g = 0
    · subst g
      right
      intro eq
      subst d
      exact ne ((type_unique f t L b hp st i p a).unique hc hd)
    · exact Or.inl z
  · intro alt eq
    subst D
    obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc.1.1.1
    have pos := (hc.1.2 x hx).symm.trans (hd.1.2 x hx)
    have z : g = 0 := by omega
    subst g
    exact (alt.resolve_left (fun ne => ne rfl)) (Subtype.ext (hc.2.symm.trans hd.2))

/-- A physical link requires different critical components. -/
def Link (L g i : ℕ) (fit : i + (L+g) ≤ t.val)
    (a d : StableTypes.family f ⟨L⟩ L) : Prop :=
  ∃ C D, Typed f t L i ((Nat.add_le_add_left (Nat.le_add_right L g) i).trans fit) a C ∧
    Typed f t L (i+g) (le_trans (le_of_eq ((Nat.add_assoc i g L).trans
      (congrArg (i + ·) (Nat.add_comm g L)))) fit) d D ∧
    C ≠ D ∧ (G).reaches C D

theorem link_test (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (g : ℕ) (fit : i+(L+g) ≤ t.val)
    (a d : StableTypes.family f ⟨L⟩ L) {C D : Set V}
    (hc : Typed f t L i ((Nat.add_le_add_left (Nat.le_add_right L g) i).trans fit) a C)
    (hd : Typed f t L (i+g) (le_trans (le_of_eq ((Nat.add_assoc i g L).trans
      (congrArg (i + ·) (Nat.add_comm g L)))) fit) d D) :
    Link f t L g i fit a d ↔ (g ≠ 0 ∨ a ≠ d) ∧ (G).reaches C D := by
  have sep := distinct f t i L b hp st g (by omega) (by omega) a d hc hd
  constructor
  · rintro ⟨X,Y,hx,hy,ne,path⟩
    have ex := (type_unique f t L b hp st i (by omega) a).unique hx hc
    have ey := (type_unique f t L b hp st (i+g) (by omega) d).unique hy hd
    subst X
    subst Y
    exact ⟨sep.mp ne,path⟩
  · rintro ⟨ok,path⟩
    exact ⟨C,D,hc,hd,sep.mpr ok,path⟩

/-- Links. The minimal test uses rows zero and g and keeps L rows
at the target. No lower bound on g beyond naturality is needed. -/
theorem links (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (g : ℕ) (fit : i+(L+g) ≤ t.val)
    (a d : StableTypes.family f ⟨L⟩ L) :
    Link f t L g i fit a d ↔
      Link f ⟨L+g⟩ L g 0 (Nat.zero_add (L+g)).le a d := by
  let u : Depth := ⟨L+g⟩
  have size : u.val = L+g := rfl
  have pk : 0+L ≤ u.val := by omega
  have pm : g+L ≤ u.val := by omega
  have qk : i+0+L ≤ t.val := by omega
  have qm : i+g+L ≤ t.val := by omega
  obtain ⟨C,hc,_⟩ := type_unique f t L b hp st (i+0) qk a
  obtain ⟨D,hd,_⟩ := type_unique f t L b hp st (i+g) qm d
  have he := project_type f t u i fit L b hp st 0 pk qk a hc
  have hf := project_type f t u i fit L b hp st g pm qm d hd
  have path := reach f t u i fit L b hp st 0 g pk pm qk qm a d hc hd he hf
  have shifted : Typed f u L (0+g) (by omega) d (project f t u i fit D) := by
    simpa only [Nat.zero_add] using hf
  exact (link_test f t i L b hp st g fit a d hc hd).trans
    ((and_congr_right (fun _ => path)).trans
      (link_test f u 0 L b hp st g (by omega) a d he shifted).symm)

/-- Any two admissible placements have the same link test. -/
theorem independent (L b : ℕ) (hp : 0 < CriticalSequence.R f)
    (st : StableCounts.Stable f L b) (g : ℕ) (fit : i+(L+g) ≤ t.val)
    (j : ℕ) (other : j+(L+g) ≤ r.val) (a d : StableTypes.family f ⟨L⟩ L) :
    Link f t L g i fit a d ↔ Link f r L g j other a d :=
  (links f t i L b hp st g fit a d).trans (links f r j L b hp st g other a d).symm

end P2A.TypeLinks
