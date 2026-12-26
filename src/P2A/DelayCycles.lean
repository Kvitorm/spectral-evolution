import P2A.DelayOperator
import Mathlib.Data.Nat.Lattice

/-! Cyclic components for two machines related by a finite delay. -/
namespace P2A.DelayCycles
open P2A.Core

variable {S T A : Type*} [DecidableEq S] [DecidableEq T]
  [Fintype S] [Fintype A] [Fintype T]

/-- Act on both tracks, even after equality. -/
def act (m : Machine S A) (l : List A) (x : S × S) : S × S :=
  (l.foldl m.step x.1, l.foldl m.step x.2)

omit [DecidableEq S] in
theorem act_append (m : Machine S A) (l r : List A) (x : S × S) :
    act m (l ++ r) x = act m r (act m l x) := by
  simp [act, List.foldl_append]

/-- The edge names record a word in reading order. -/
theorem labels (m : Machine S A) {p q : Pair S} {n : ℕ}
    (w : m.pairGraph.Walk p q n) :
    ∃ l : List A, l.length = n ∧ act m l p.val = q.val := by
  induction w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons e _ ih =>
    obtain ⟨l, hl, ha⟩ := ih
    exact ⟨e.val.2 :: l, congrArg Nat.succ hl, ha⟩

/-- A distinct endpoint guarantees that no earlier step merged. -/
theorem walk (m : Machine S A) {p q : Pair S} (l : List A)
    (h : act m l p.val = q.val) :
    Nonempty (m.pairGraph.Walk p q l.length) := by
  induction l generalizing p with
  | nil =>
    have e : p = q := Subtype.ext h
    subst q
    exact ⟨.nil p⟩
  | cons a l ih =>
    have ne : m.step p.val.1 a ≠ m.step p.val.2 a := by
      intro he
      apply q.property
      rw [← h]
      change l.foldl m.step (m.step p.val.1 a) = l.foldl m.step (m.step p.val.2 a)
      rw [he]
    let e : m.Edge := ⟨(p,a), ne⟩
    obtain ⟨t⟩ := ih (p := m.pairGraph.dst e) h
    exact ⟨.cons e t⟩

/-- Several whole laps, with no assumption on the delay relative to a lap. -/
def laps (v : List A) : ℕ → List A
  | 0 => []
  | n + 1 => v ++ laps v n

omit [Fintype A] in
theorem laps_long {v : List A} (hv : 0 < v.length) (n : ℕ) :
    n ≤ (laps v n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [laps, List.length_append]; omega

omit [DecidableEq S] in
theorem act_laps (m : Machine S A) (v : List A) (n : ℕ) (x : S × S) :
    act m (laps v n) x = (act m v)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [laps, act_append, ih, Function.iterate_succ_apply]

/-- The relation does not project a pair to a vertex on the diagonal. -/
def Projects (R : S → T) (p : Pair S) (q : Pair T) : Prop :=
  Prod.map R R p.val = q.val

def Loop (m : Machine S A) (p : Pair S) : Prop :=
  ∃ n : ℕ, Nonempty (m.pairGraph.Walk p p (n+1))

theorem loop_iff (m : Machine S A) (p : Pair S) :
    Loop m p ↔ ∃ v : List A, 0 < v.length ∧ act m v p.val = p.val := by
  constructor
  · rintro ⟨n, ⟨w⟩⟩
    obtain ⟨v, h, e⟩ := labels m w
    exact ⟨v, h.symm ▸ Nat.succ_pos n, e⟩
  · rintro ⟨v, h, e⟩
    have w := walk m (p := p) (q := p) v e
    exact ⟨v.length - 1, by rw [Nat.sub_add_cancel h]; exact w⟩

variable (m : Machine S A) (k : Machine T A) (R : S → T)
    (step : ∀ s a, R (m.step s a) = k.step (R s) a)
    (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hm : ∀ s w, m.run (k := ⟨d⟩) s w = B (R s) w)
    (hk : ∀ u w, k.run (k := ⟨d⟩) u w = R (B u w))

omit [DecidableEq S] [DecidableEq T] in
include step in
theorem project_act (l : List A) (x : S × S) :
    Prod.map R R (act m l x) = act k l (Prod.map R R x) := by
  have h (s : S) := DelayOperator.run_map m k R step (n := ⟨l.length⟩) s l.get
  simp only [Machine.run, List.ofFn_get] at h
  exact Prod.ext (h x.1) (h x.2)

omit [DecidableEq T] [DecidableEq S] [Fintype T] in
include hm in
theorem sync (l : List A) (hl : d ≤ l.length) {x y : S × S}
    (e : Prod.map R R x = Prod.map R R y) : act m l x = act m l y := by
  have first (v : List A) (hv : v.length = d) : act m v x = act m v y := by
    subst d
    have h (s : S) := hm s v.get
    simp only [Machine.run, List.ofFn_get] at h
    have a : R x.1 = R y.1 := congrArg Prod.fst e
    have b : R x.2 = R y.2 := congrArg Prod.snd e
    simp only [act, h, a, b]
  have he := first (l.take d) (List.length_take_of_le hl)
  rw [← List.take_append_drop d l, act_append, act_append, he]

omit [DecidableEq S] [DecidableEq T] [Fintype S] in
include hk in
theorem after_delay (l : List A) (hl : d ≤ l.length) (y : T × T) :
    ∃ x : S × S, Prod.map R R x = act k l y := by
  have lastPart (v : List A) (hv : v.length = d) (z : T × T) :
      ∃ x : S × S, Prod.map R R x = act k v z := by
    subst d
    have h (u : T) := hk u v.get
    simp only [Machine.run, List.ofFn_get] at h
    exact ⟨(B z.1 v.get, B z.2 v.get), Prod.ext (h z.1).symm (h z.2).symm⟩
  have he : (l.drop (l.length - d)).length = d := by rw [List.length_drop]; omega
  rw [← List.take_append_drop (l.length - d) l, act_append]
  exact lastPart _ he _

omit [DecidableEq T] [Fintype T] in
include hm in
theorem projects_of_loop {p : Pair S} (hp : Loop m p) :
    ∃ q : Pair T, Projects R p q := by
  obtain ⟨v,hv,e⟩ := (loop_iff m p).mp hp
  have h : act m (laps v d) p.val = p.val := by
    rw [act_laps, Function.iterate_fixed e]
  have ne : R p.val.1 ≠ R p.val.2 := by
    intro he
    have s := sync m R d B hm _ (laps_long hv d) (x := p.val)
      (y := (p.val.1, p.val.1)) (Prod.ext rfl he.symm)
    apply p.property
    rw [← h, s]
    rfl
  exact ⟨⟨_, ne⟩, rfl⟩

omit [DecidableEq S] [DecidableEq T] in
include step hm hk in
/-- Exact lift for each marked positive return word. The vertex may depend on the word. -/
theorem lift_word {q : Pair T} {v : List A} (hv : 0 < v.length)
    (e : act k v q.val = q.val) :
    ∃! p : Pair S, Projects R p q ∧ act m v p.val = p.val := by
  have h : act k (laps v d) q.val = q.val := by
    rw [act_laps, Function.iterate_fixed e]
  obtain ⟨x, hx⟩ := after_delay k R d B hk _ (laps_long hv d) q.val
  rw [h] at hx
  let y := act m (laps v d) x
  have hy : Prod.map R R y = q.val := by
    unfold y
    rw [project_act m k R step, hx, h]
  have ne : y.1 ≠ y.2 := by
    intro he
    apply q.property
    rw [← hy]
    exact congrArg R he
  have eq : Prod.map R R (act m v x) = Prod.map R R x := by
    rw [project_act m k R step, hx, e]
  have f : act m v y = y := by
    have s := sync m R d B hm _ (laps_long hv d) eq
    rw [act_laps, act_laps, ← Function.iterate_succ_apply,
        Function.iterate_succ_apply'] at s
    unfold y
    rw [act_laps]
    exact s
  refine ⟨⟨y, ne⟩, ⟨hy, f⟩, ?_⟩
  rintro p ⟨hp, ep⟩
  have s := sync m R d B hm _ (laps_long hv d) (x := p.val) (y := y)
    (hp.trans hy.symm)
  rw [act_laps, act_laps, Function.iterate_fixed ep, Function.iterate_fixed f] at s
  exact Subtype.ext s

include step in
theorem project_walk {p p' : Pair S} {q q' : Pair T} {n : ℕ}
    (hp : Projects R p q) (hp' : Projects R p' q')
    (w : m.pairGraph.Walk p p' n) : Nonempty (k.pairGraph.Walk q q' n) := by
  obtain ⟨l, rfl, h⟩ := labels m w
  apply walk k
  unfold Projects at hp hp'
  rw [← hp, ← project_act m k R step, h, hp']

include step in
theorem project_loop {p : Pair S} {q : Pair T}
    (hp : Loop m p) (e : Projects R p q) : Loop k q := by
  obtain ⟨n, ⟨w⟩⟩ := hp
  exact ⟨n, project_walk m k R step e e w⟩

include step hm hk in
theorem lift_loop {q : Pair T} (hq : Loop k q) :
    ∃ p : Pair S, Loop m p ∧ Projects R p q := by
  obtain ⟨v,hv,e⟩ := (loop_iff k q).mp hq
  obtain ⟨p, h, f⟩ := (lift_word m k R step d B hm hk hv e).exists
  exact ⟨p, (loop_iff m p).mpr ⟨v,hv,f⟩, h⟩

include step hm in
/-- Only the destination must be cyclic. Appending its return can change the length. -/
theorem reach_iff {p p' : Pair S} {q q' : Pair T}
    (hp : Projects R p q) (hp' : Projects R p' q') (last : Loop m p') :
    m.pairGraph.reach p p' ↔ k.pairGraph.reach q q' := by
  constructor
  · rintro ⟨n, ⟨w⟩⟩
    exact ⟨n, project_walk m k R step hp hp' w⟩
  · rintro ⟨n, ⟨w⟩⟩
    obtain ⟨l, _, h⟩ := labels k w
    obtain ⟨v, hv, e⟩ := (loop_iff m p').mp last
    have eq : Prod.map R R (act m l p.val) = Prod.map R R p'.val := by
      unfold Projects at hp hp'
      rw [project_act m k R step, hp, h, hp']
    refine ⟨_, walk m (l ++ laps v d) ?_⟩
    rw [act_append, sync m R d B hm _ (laps_long hv d) eq,
      act_laps, Function.iterate_fixed e]

section Components
variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E}

theorem join_walk {x y z : V} {i j : ℕ} (u : G.Walk x y i) (v : G.Walk y z j) :
    Nonempty (G.Walk x z (j+i)) := by
  induction u with
  | nil => exact ⟨v⟩
  | cons e _ ih =>
    obtain ⟨w⟩ := ih v
    exact ⟨.cons e w⟩

theorem trans {x y z : V} (u : G.reach x y) (v : G.reach y z) : G.reach x z := by
  obtain ⟨_, ⟨a⟩⟩ := u
  obtain ⟨_, ⟨b⟩⟩ := v
  exact ⟨_, join_walk a b⟩

theorem root_mem (G : Graph V E) (x : V) : x ∈ G.component x :=
  ⟨⟨0, ⟨.nil x⟩⟩, ⟨0, ⟨.nil x⟩⟩⟩

theorem component_at {C : Set V} (hC : G.isSCC C) {x : V} (hx : x ∈ C) :
    C = G.component x := by
  obtain ⟨a,rfl⟩ := hC
  ext y
  exact ⟨fun h => ⟨trans hx.2 h.1, trans h.2 hx.1⟩,
    fun h => ⟨trans hx.1 h.1, trans h.2 hx.2⟩⟩

end Components

theorem loop_of_mem {C : Set (Pair S)} (hC : m.pairGraph.cyclic C)
    {p : Pair S} (hp : p ∈ C) : Loop m p := by
  obtain ⟨sc, a, ha, n, ⟨w⟩⟩ := hC
  rw [component_at sc ha] at hp
  obtain ⟨i, ⟨u⟩⟩ := hp.2
  obtain ⟨j, ⟨v⟩⟩ := hp.1
  obtain ⟨t⟩ := join_walk u w
  exact ⟨j + (n+1+i) - 1, by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j + (n+1+i))]
    exact join_walk t v⟩

theorem cyclic_of_loop {p : Pair S} (hp : Loop m p) :
    m.pairGraph.cyclic (m.pairGraph.component p) :=
  ⟨⟨p,rfl⟩, p, root_mem _ _, hp⟩

/-- Cyclic SCCs as actual maximal sets of vertices. -/
abbrev Classes (m : Machine S A) := {C : Set (Pair S) // m.pairGraph.cyclic C}

def image (R : S → T) (C : Set (Pair S)) : Set (Pair T) :=
  {q | ∃ p ∈ C, Projects R p q}

include step hm hk in
theorem image_component {C : Set (Pair S)} (hC : m.pairGraph.cyclic C)
    {p : Pair S} (hp : p ∈ C) {q : Pair T} (e : Projects R p q) :
    image R C = k.pairGraph.component q := by
  have eq := component_at hC.1 hp
  have lp := loop_of_mem m hC hp
  have lq := project_loop m k R step lp e
  ext y
  constructor
  · rintro ⟨x, hx, f⟩
    have lx := loop_of_mem m hC hx
    rw [eq] at hx
    exact ⟨(reach_iff m k R step d B hm e f lx).mp hx.1,
      (reach_iff m k R step d B hm f e lp).mp hx.2⟩
  · intro hy
    have ly := loop_of_mem k (cyclic_of_loop k lq) hy
    obtain ⟨x, lx, f⟩ := lift_loop m k R step d B hm hk ly
    refine ⟨x, ?_, f⟩
    rw [eq]
    exact ⟨(reach_iff m k R step d B hm e f lx).mpr hy.1,
      (reach_iff m k R step d B hm f e lp).mpr hy.2⟩

include step hm hk in
theorem image_cyclic {C : Set (Pair S)} (hC : m.pairGraph.cyclic C) :
    k.pairGraph.cyclic (image R C) := by
  obtain ⟨p, hp, lp⟩ := hC.2
  obtain ⟨q,e⟩ := projects_of_loop m R d B hm (p := p) lp
  rw [image_component m k R step d B hm hk hC hp e]
  exact cyclic_of_loop k (project_loop m k R step lp e)

include step hm in
/-- A cyclic preimage belongs to the uniquely determined source component. -/
theorem mem_image_iff {C : Set (Pair S)} (hC : m.pairGraph.cyclic C)
    {p : Pair S} (lp : Loop m p) {q : Pair T} (e : Projects R p q) :
    q ∈ image R C ↔ p ∈ C := by
  refine ⟨?_, fun hp => ⟨p,hp,e⟩⟩
  rintro ⟨x, hx, f⟩
  have lx := loop_of_mem m hC hx
  have self : k.pairGraph.reach q q := ⟨0, ⟨.nil q⟩⟩
  rw [component_at hC.1 hx]
  exact ⟨(reach_iff m k R step d B hm f e lp).mpr self,
    (reach_iff m k R step d B hm e f lx).mpr self⟩

def send (C : Classes m) : Classes k :=
  ⟨image R C.val, image_cyclic m k R step d B hm hk C.property⟩

include step hm hk in
theorem bijective : Function.Bijective (send m k R step d B hm hk) := by
  constructor
  · intro C D h
    have eq : image R C.val = image R D.val := congrArg Subtype.val h
    obtain ⟨x,hx,lx⟩ := C.property.2
    obtain ⟨q, e⟩ := projects_of_loop m R d B hm (p := x) lx
    have hq : q ∈ image R C.val := ⟨x,hx,e⟩
    rw [eq] at hq
    have hy := (mem_image_iff m k R step d B hm D.property lx e).mp hq
    exact Subtype.ext ((component_at C.property.1 hx).trans
      (component_at D.property.1 hy).symm)
  · intro D
    obtain ⟨q,hq,lq⟩ := D.property.2
    obtain ⟨p, lp, e⟩ := lift_loop m k R step d B hm hk (q := q) lq
    refine ⟨⟨_, cyclic_of_loop m lp⟩, Subtype.ext ?_⟩
    exact (image_component m k R step d B hm hk (cyclic_of_loop m lp)
      (root_mem _ _) e).trans (component_at D.property.1 hq).symm

/-- The forward map takes the set of all projected vertices of the class. -/
noncomputable def correspondence : Classes m ≃ Classes k :=
  Equiv.ofBijective _ (bijective m k R step d B hm hk)

theorem correspondence_val (C : Classes m) :
    (correspondence m k R step d B hm hk C).val = image R C.val := rfl

include step hm hk in
theorem reaches_iff (C D : Classes m) :
    m.pairGraph.reaches C.val D.val ↔
      k.pairGraph.reaches (correspondence m k R step d B hm hk C).val
        (correspondence m k R step d B hm hk D).val := by
  rw [correspondence_val, correspondence_val]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    have lx := loop_of_mem m C.property hx
    have ly := loop_of_mem m D.property hy
    obtain ⟨q,e⟩ := projects_of_loop m R d B hm lx
    obtain ⟨r,f⟩ := projects_of_loop m R d B hm ly
    exact ⟨q, ⟨x,hx,e⟩, r, ⟨y,hy,f⟩, (reach_iff m k R step d B hm e f ly).mp h⟩
  · rintro ⟨q, ⟨x,hx,e⟩, r, ⟨y,hy,f⟩, h⟩
    exact ⟨x,hx,y,hy,(reach_iff m k R step d B hm e f (loop_of_mem m D.property hy)).mpr h⟩

/-- Positive lengths anywhere in the class, without fixing one representative. -/
def lengths (C : Classes m) : Set ℕ :=
  {n | 0 < n ∧ ∃ p ∈ C.val, Nonempty (m.pairGraph.Walk p p n)}

include step hm hk in
theorem lengths_eq (C : Classes m) :
    lengths m C = lengths k (correspondence m k R step d B hm hk C) := by
  ext n
  constructor
  · rintro ⟨hn, p, hp, ⟨w⟩⟩
    obtain ⟨q,e⟩ := projects_of_loop m R d B hm (loop_of_mem m C.property hp)
    exact ⟨hn, q, ⟨p,hp,e⟩, project_walk m k R step e e w⟩
  · rintro ⟨hn, q, hq, ⟨w⟩⟩
    obtain ⟨v, rfl, h⟩ := labels k w
    obtain ⟨p,e,f⟩ := (lift_word m k R step d B hm hk hn h).exists
    have lp := (loop_iff m p).mpr ⟨v,hn,f⟩
    have hp := (mem_image_iff m k R step d B hm C.property lp e).mp hq
    exact ⟨hn, p, hp, walk m v f⟩

/-- Greatest common divisor of all positive closed walk lengths in the class. -/
noncomputable def period (C : Classes m) : ℕ :=
  sSup {g : ℕ | ∀ n ∈ lengths m C, g ∣ n}

theorem period_spec (C : Classes m) :
    (∀ n ∈ lengths m C, period m C ∣ n) ∧
    (∀ g : ℕ, (∀ n ∈ lengths m C, g ∣ n) → g ≤ period m C) := by
  let D := {g : ℕ | ∀ n ∈ lengths m C, g ∣ n}
  obtain ⟨p,hp,n,w⟩ := C.property.2
  have mem : n+1 ∈ lengths m C := ⟨Nat.succ_pos n, p,hp,w⟩
  have b : BddAbove D := ⟨n+1, fun g h => Nat.le_of_dvd (Nat.succ_pos n) (h _ mem)⟩
  have one : (1 : ℕ) ∈ D := fun _ _ => one_dvd _
  exact ⟨Nat.sSup_mem ⟨1,one⟩ b, fun _ h => le_csSup b h⟩

include step hm hk in
theorem period_eq (C : Classes m) :
    period m C = period k (correspondence m k R step d B hm hk C) := by
  unfold period
  rw [lengths_eq m k R step d B hm hk C]

end P2A.DelayCycles
