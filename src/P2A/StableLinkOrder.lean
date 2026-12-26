import P2A.TypeLinks
import P2A.LiftChains

/-! # The order on stable critical classes

Offsets are zero-based. A label is a whole top critical component of the
depth-L stack. A link compares distinct physical components.
-/

namespace P2A.StableLinkOrder

open P2A.Core P2A.Cascade P2A.CriticalLift P2A.TypeLinks

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t : Depth) (L b : ℕ) (hp : 0 < CriticalSequence.R f) (st : StableCounts.Stable f L b)

local notation "V" => Pair (Stack f t)
local notation "G" => Machine.pairGraph (machine f t)

/-- The common test at the top of the shortest fitting stack. -/
def link (a d : ↥(StableTypes.family f ⟨L⟩ L)) (g : ℕ) : Prop :=
  TypeLinks.Link f ⟨L+g⟩ L g 0 (Nat.zero_add _).le a d

def Strict (C D : Set V) : Prop :=
  C ≠ D ∧ (G).reaches C D

/-- Paths in both directions force equality of whole components. -/
theorem mutual_eq {C D : Set V} (hc : (G).isSCC C) (hd : (G).isSCC D)
    (cd : (G).reaches C D) (dc : (G).reaches D C) : C = D := by
  obtain ⟨x,hx,y,hy,p⟩ := cd
  obtain ⟨z,hz,w,hw,q⟩ := dc
  have back := PeriodSupport.reach_trans G (PeriodSupport.same_scc G hd hy hz)
    (PeriodSupport.reach_trans G q (PeriodSupport.same_scc G hc hw hx))
  have mem := LiftReach.mem_of_round_trip hc hx p back
  exact (LiftReach.scc_eq_component hc mem).trans (LiftReach.scc_eq_component hd hy).symm

theorem strict_trans {C D E : Set V} (hc : (G).isSCC C) (hd : (G).isSCC D)
    (cd : Strict f t C D) (de : Strict f t D E) : Strict f t C E := by
  refine ⟨?_,LiftChains.connect hd cd.2 de.2⟩
  intro eq
  subst E
  exact cd.1 (mutual_eq f t hc hd cd.2 de.2)

include hp st in
/-- Place both links in a single stack, gluing at the common class. -/
theorem glue (i g k : ℕ) (fit : i + (L + (g+k)) ≤ t.val)
    {a d e : ↥(StableTypes.family f ⟨L⟩ L)} (ad : link f L a d g) (de : link f L d e k) :
    TypeLinks.Link f t L (g+k) i fit a e := by
  obtain ⟨C,D,hc,hd,cd,p⟩ := (TypeLinks.links f t i L b hp st g (by omega) a d).mpr ad
  obtain ⟨D',E,hd',he,de',q⟩ := (TypeLinks.links f t (i+g) L b hp st k (by omega) d e).mpr de
  have eq := (type_unique f t L b hp st (i+g) (by omega) d).unique hd' hd
  subst D'
  have result := strict_trans f t hc.1.1.1 hd.1.1.1 ⟨cd,p⟩ ⟨de',q⟩
  have last : Typed f t L (i+(g+k)) (by omega) e E := by
    simpa only [Nat.add_assoc] using he
  exact ⟨C,E,hc,last,result⟩

include hp st in
theorem link_add {a d e : ↥(StableTypes.family f ⟨L⟩ L)} {g k : ℕ}
    (ad : link f L a d g) (de : link f L d e k) : link f L a e (g+k) :=
  glue f ⟨L+(g+k)⟩ L b hp st 0 g k (Nat.zero_add _).le ad de

/-! ## Strict order at gap zero -/

include hp st in
theorem zero_ne {a d : ↥(StableTypes.family f ⟨L⟩ L)} (ad : link f L a d 0) : a ≠ d := by
  obtain ⟨C,D,hc,hd,ne,_⟩ := ad
  intro same
  subst d
  exact ne ((type_unique f ⟨L⟩ L b hp st 0 (Nat.zero_add _).le a).unique hc hd)

include hp st in
theorem zero_irrefl (a : ↥(StableTypes.family f ⟨L⟩ L)) : ¬ link f L a a 0 :=
  fun h => zero_ne f L b hp st h rfl

include hp st in
theorem zero_trans {a d e : ↥(StableTypes.family f ⟨L⟩ L)} (ad : link f L a d 0) (de : link f L d e 0) :
    link f L a e 0 :=
  link_add f L b hp st ad de

include hp st in
theorem return_positive {a d : ↥(StableTypes.family f ⟨L⟩ L)} {g k : ℕ}
    (ad : link f L a d g) (da : link f L d a k) : 0 < g+k := by
  have loop := link_add f L b hp st ad da
  exact Nat.pos_of_ne_zero (fun eq => zero_irrefl f L b hp st a (eq ▸ loop))

/-! ## Specified representatives -/

/-- First differences can only move downwards on a path. -/
theorem offset_le {i j : ℕ} {C D : Set V} (hc : AtRow f t i C) (hd : AtRow f t j D)
    (path : (G).reaches C D) : i ≤ j := by
  obtain ⟨x,hx,y,hy,n,⟨walk⟩⟩ := path
  have mono := CyclicLayer.layer_walk f t walk
  change t.val - (CyclicLayer.first f t y).val ≤ t.val - (CyclicLayer.first f t x).val at mono
  have bx := (CyclicLayer.first f t x).isLt
  have ix := hc.2 x hx
  have iy := hd.2 y hy
  omega

include hp st in
theorem strict_gap {i g : ℕ} {p : i+L ≤ t.val} {q : i+g+L ≤ t.val}
    {a d : ↥(StableTypes.family f ⟨L⟩ L)} {C D : Set V} (hc : Typed f t L i p a C) (hd : Typed f t L (i+g) q d D) :
    Strict f t C D ↔ link f L a d g := by
  have fit : i+(L+g) ≤ t.val := by omega
  have sep := TypeLinks.distinct f t i L b hp st g p q a d hc hd
  have test := TypeLinks.link_test f t i L b hp st g fit a d hc hd
  exact (and_congr_left (fun _ => sep)).trans
    (test.symm.trans (TypeLinks.links f t i L b hp st g fit a d))

include hp st in
theorem ordered_iff {i j : ℕ} {p : i+L ≤ t.val} {q : j+L ≤ t.val}
    {a d : ↥(StableTypes.family f ⟨L⟩ L)} {C D : Set V} (hc : Typed f t L i p a C) (hd : Typed f t L j q d D)
    (ij : i ≤ j) : Strict f t C D ↔ link f L a d (j-i) := by
  obtain ⟨g,rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [Nat.add_sub_cancel_left]
  exact strict_gap f t L b hp st hc hd

include hp st in
theorem strict_iff {i j : ℕ} {p : i+L ≤ t.val} {q : j+L ≤ t.val}
    {a d : ↥(StableTypes.family f ⟨L⟩ L)} {C D : Set V} (hc : Typed f t L i p a C) (hd : Typed f t L j q d D) :
    Strict f t C D ↔ i ≤ j ∧ link f L a d (j-i) := by
  constructor
  · intro h
    have le := offset_le f t hc.1 hd.1 h.2
    exact ⟨le,(ordered_iff f t L b hp st hc hd le).mp h⟩
  · rintro ⟨le,e⟩
    exact (ordered_iff f t L b hp st hc hd le).mpr e

/-! ## Fitting positions and stable components -/

/-- Unlike a truncated subtraction bound, this fit test also works at t < L. -/
def places : Set (ℕ × ↥(StableTypes.family f ⟨L⟩ L)) := {p | p.1 + L ≤ t.val}


/-- Stability is expressed intrinsically on the remaining layers. -/
def stable : Set (Set V) :=
  {C | Critical G C ∧ ∀ x ∈ C, L ≤ (CyclicLayer.layer f t x).val}

def Names (p : ↥(places f t L)) (C : Set V) : Prop :=
  Typed f t L p.val.1 p.property p.val.2 C

theorem layer_offset (j : Layer t) (C : Set V) :
    C ∈ StableTypes.family f t j.val ↔ AtRow f t (t.val-j.val) C := by
  constructor
  · intro h
    exact ⟨h.1,fun x hx => (StableTypes.layer_iff f t j x).mp (h.2 x hx)⟩
  · intro h
    exact ⟨h.1,fun x hx => (StableTypes.layer_iff f t j x).mpr (h.2 x hx)⟩

theorem stable_iff (C : Set V) :
    C ∈ stable f t L ↔ ∃ j : Layer t, L ≤ j.val ∧ C ∈ StableTypes.family f t j.val := by
  constructor
  · intro hc
    obtain ⟨x,hx⟩ := LiftReach.scc_nonempty hc.1.1
    exact ⟨CyclicLayer.layer f t x,hc.2 x hx,hc.1,
      fun y hy => CyclicLayer.layer_component f t hc.1.1 hy hx⟩
  · rintro ⟨j,le,h⟩
    exact ⟨h.1,fun x hx => le.trans (h.2 x hx).ge⟩

theorem names_layer {p : ↥(places f t L)} {C : Set V} (h : Names f t L p C) :
    C ∈ StableTypes.family f t (t.val-p.val.1) ∧ C ∈ stable f t L := by
  have fit : p.val.1 + L ≤ t.val := p.property
  have layer (x : V) (hx : x ∈ C) : (CyclicLayer.layer f t x).val = t.val-p.val.1 := by
    change t.val - (CyclicLayer.first f t x).val = _
    rw [h.1.2 x hx]
  exact ⟨⟨h.1.1,layer⟩,h.1.1,fun x hx => by rw [layer x hx]; omega⟩

theorem same_name {p q : ↥(places f t L)} {C : Set V} (h : Names f t L p C)
    (k : Names f t L q C) : p = q := by
  rcases p with ⟨⟨i,a⟩,pi⟩
  rcases q with ⟨⟨j,d⟩,pj⟩
  obtain ⟨x,hx⟩ := LiftReach.scc_nonempty h.1.1.1
  have ij : i = j := (h.1.2 x hx).symm.trans (k.1.2 x hx)
  subst j
  have ad : a = d := Subtype.ext (h.2.symm.trans k.2)
  subst d
  rfl

include hp st in
theorem class_unique (p : ↥(places f t L)) : ∃! C, Names f t L p C :=
  type_unique f t L b hp st p.val.1 p.property p.val.2

include hp st in
theorem name_unique {C : Set V} (hc : C ∈ stable f t L) :
    ∃! p : ↥(places f t L), Names f t L p C := by
  obtain ⟨j,le,hj⟩ := (stable_iff f t L C).mp hc
  let i := t.val-j.val
  have bound := j.le
  have fit : i+L ≤ t.val := by dsimp [i]; omega
  have row : AtRow f t i C := (layer_offset f t j C).mp hj
  let D := TypeLinks.project f t ⟨L⟩ i fit C
  have top : AtRow f ⟨L⟩ 0 D :=
    (project_row f t ⟨L⟩ i fit hp 0 st.1.1 row).1
  have typed : D ∈ StableTypes.family f ⟨L⟩ L := by
    refine ⟨top.1,?_⟩
    intro x hx
    change L - (CyclicLayer.first f ⟨L⟩ x).val = L
    rw [top.2 x hx,Nat.sub_zero]
  let p : ↥(places f t L) := ⟨(i,⟨D,typed⟩),fit⟩
  have named : Names f t L p C := ⟨row,rfl⟩
  exact ⟨p,named,fun _ other => same_name f t L other named⟩

noncomputable def rep (p : ↥(places f t L)) : Set V :=
  Classical.choose (class_unique f t L b hp st p).exists

theorem rep_names (p : ↥(places f t L)) : Names f t L p (rep f t L b hp st p) :=
  Classical.choose_spec (class_unique f t L b hp st p).exists

theorem rep_iff (p : ↥(places f t L)) (C : Set V) : rep f t L b hp st p = C ↔ Names f t L p C := by
  constructor
  · rintro rfl
    exact rep_names f t L b hp st p
  · exact (class_unique f t L b hp st p).unique (rep_names f t L b hp st p)

theorem rep_injective : Function.Injective (rep f t L b hp st) := by
  intro p q eq
  exact same_name f t L ((rep_iff f t L b hp st p _).mp eq) (rep_names f t L b hp st q)

/-! ## Ordered pair lists and stable chains -/

def Before (p q : ↥(places f t L)) : Prop :=
  p.val.1 ≤ q.val.1 ∧ link f L p.val.2 q.val.2 (q.val.1-p.val.1)

local notation "R" => rep f t L b hp st

theorem before_iff (p q : ↥(places f t L)) : Before f t L p q ↔ Strict f t (R p) (R q) :=
  (strict_iff f t L b hp st (rep_names f t L b hp st p) (rep_names f t L b hp st q)).symm

theorem chain_iff (ps : List ↥(places f t L)) :
    ps.Pairwise (Before f t L) ↔ LiftChains.Chain G (ps.map R) := by
  induction ps with
  | nil => exact ⟨fun _ => LiftChains.nil_chain G,fun _ => .nil⟩
  | cons p ps ih =>
    rw [List.pairwise_cons,List.map_cons,LiftChains.chain_cons,← ih]
    constructor
    · rintro ⟨first,tail⟩
      refine ⟨(rep_names f t L b hp st p).1.1,?_,?_,tail⟩
      · intro mem
        obtain ⟨q,hq,eq⟩ := List.mem_map.mp mem
        exact ((before_iff f t L b hp st p q).mp (first q hq)).1 eq.symm
      · intro D mem
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
        exact ((before_iff f t L b hp st p q).mp (first q hq)).2
    · rintro ⟨_,ne,reach,tail⟩
      refine ⟨?_,tail⟩
      intro q hq
      have mem := List.mem_map_of_mem (f := R) hq
      exact (before_iff f t L b hp st p q).mpr
        ⟨fun eq => ne (eq.symm ▸ mem),reach _ mem⟩

theorem map_stable (ps : List ↥(places f t L)) : ∀ C ∈ ps.map R, C ∈ stable f t L := by
  intro C hc
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
  exact (names_layer f t L (rep_names f t L b hp st p)).2

theorem map_unique {ps qs : List ↥(places f t L)} (e : ps.map R = qs.map R) : ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs => simp at e
  | cons p ps ih =>
    cases qs with
    | nil => simp at e
    | cons q qs =>
      obtain ⟨head,tail⟩ := List.cons.inj e
      exact congrArg₂ List.cons (rep_injective f t L b hp st head) (ih tail)

theorem decode (cs : List (Set V)) (hs : ∀ C ∈ cs, C ∈ stable f t L) :
    ∃ ps : List ↥(places f t L), ps.map R = cs := by
  induction cs with
  | nil => exact ⟨[],rfl⟩
  | cons C cs ih =>
    obtain ⟨p,hp',_⟩ := name_unique f t L b hp st (hs C List.mem_cons_self)
    obtain ⟨ps,eq⟩ := ih (fun D hd => hs D (List.mem_cons_of_mem _ hd))
    exact ⟨p :: ps,congrArg₂ List.cons ((rep_iff f t L b hp st p C).mpr hp') eq⟩

include hp st in
/-- Every stable chain, including the empty list, has a unique ordered
description. The map recovers the original list exactly, in order. -/
theorem recover {cs : List (Set V)} (chain : LiftChains.Chain G cs)
    (hs : ∀ C ∈ cs, C ∈ stable f t L) :
    ∃! ps : List ↥(places f t L), ps.Pairwise (Before f t L) ∧ ps.map R = cs ∧ ps.length = cs.length := by
  obtain ⟨ps,rfl⟩ := decode f t L b hp st cs hs
  exact ⟨ps,⟨(chain_iff f t L b hp st ps).mpr chain,rfl,(List.length_map R).symm⟩,
    fun _ h => map_unique f t L b hp st h.2.1⟩

end P2A.StableLinkOrder
