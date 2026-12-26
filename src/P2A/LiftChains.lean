import P2A.CriticalLift

/-! Transfer of ordered critical chains across a finite directed graph lift. -/

open P2A.Core P2A.CriticalLift P2A.LiftReach
open scoped Classical
namespace P2A.LiftChains

universe u v w z
variable {X : Type u} {E : Type v} {Y : Type w} {F : Type z}
  [Fintype X] [Fintype E] [Fintype Y] [Fintype F]
  [DecidableEq X] [DecidableEq Y]
  {G : Graph X E} {B : Graph Y F}
  {C C' : Set X} {D D' : Set Y}
  {cs : List (Set X)} {ds : List (Set Y)}

/-- Every earlier component can reach every later one, across any
number of intermediate vertices. Length counts distinct components. -/
def Chain (G : Graph X E) (cs : List (Set X)) : Prop :=
  (∀ C ∈ cs, Critical G C) ∧ cs.Nodup ∧ cs.Pairwise G.reaches

theorem nil_chain (G : Graph X E) : Chain G [] := by simp [Chain]

theorem chain_cons :
    Chain G (C :: cs) ↔ Critical G C ∧ C ∉ cs ∧
      (∀ A ∈ cs, G.reaches C A) ∧ Chain G cs := by
  simp only [Chain, List.forall_mem_cons, List.nodup_cons, List.pairwise_cons]
  tauto

omit [DecidableEq X] in
theorem connect {A : Set X} (s : G.isSCC A) (h : G.reaches C A)
    (k : G.reaches A C') : G.reaches C C' := by
  obtain ⟨x,hx,y,hy,p⟩ := h
  obtain ⟨z,hz,t,ht,q⟩ := k
  exact ⟨x,hx,t,ht,PeriodSupport.reach_trans G p
    (PeriodSupport.reach_trans G (PeriodSupport.same_scc G s hy hz) q)⟩

section Transfer
variable (L : G.Lift B)

/-- Containment in a base SCC uniquely determines that SCC as the
direct image. Criticality of the containing class follows as well. -/
theorem unique_base (pos : 0 < rho B) (hc : Critical G C) :
    Critical B (L.vertex '' C) ∧ CriticalOver L C (L.vertex '' C) ∧
    ∀ D, B.isSCC D → Above L C D → D = L.vertex '' C := by
  obtain ⟨A,ha,u⟩ := (critical_lift L pos).2.2.1 C hc
  rw [(onto_closed L ha u).1]
  refine ⟨ha,u,?_⟩
  intro D sd a
  obtain ⟨x,hx⟩ := scc_nonempty hc.1
  exact (scc_eq_component sd (a x hx)).trans
    (scc_eq_component ha.1 (u.2 x hx)).symm

theorem project (pos : 0 < rho B) (h : Chain G cs) :
    Chain B (cs.map (Set.image L.vertex)) ∧
    (cs.map (Set.image L.vertex)).length = cs.length := by
  have info := fun C hc => unique_base L pos (h.1 C hc)
  refine ⟨⟨?_, ?_, ?_⟩, List.length_map _⟩
  · intro D hd
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hd
    exact (info C hc).1
  · unfold List.Nodup
    rw [List.pairwise_map]
    have aux : cs.Pairwise (fun a b => a ≠ b ∧ G.reaches a b) :=
      List.Pairwise.and h.2.1 h.2.2
    refine aux.imp_of_mem ?_
    rintro A T ha ht ⟨same,p⟩ eq
    have t : CriticalOver L T (L.vertex '' A) := eq.symm ▸ (info T ht).2.1
    exact separate L (info A ha).1 (info A ha).2.1 t same p
  · rw [List.pairwise_map]
    exact h.2.2.imp_of_mem fun ha ht p =>
      project_reaches L (info _ ha).2.1.2 (info _ ht).2.1.2 p

/-- The head C is prescribed. At each step we choose a reachable target
for the current source. The equality records the entire projected list. -/
theorem lift_from (h : Chain B (D :: ds)) (u : CriticalOver L C D) :
    ∃ cs, Chain G (C :: cs) ∧ (C :: cs).map (Set.image L.vertex) = D :: ds := by
  induction ds generalizing D C with
  | nil =>
    obtain ⟨hd,_,_,_⟩ := chain_cons.mp h
    refine ⟨[], chain_cons.mpr ⟨u.1, by simp, by simp, nil_chain G⟩, ?_⟩
    simp only [List.map_cons, List.map_nil, (onto_closed L hd u).1]
  | cons A tail ih =>
    obtain ⟨hd,ne,r,ht⟩ := chain_cons.mp h
    have ha := (chain_cons.mp ht).1
    obtain ⟨T,t,p⟩ := (every_source L hd ha).mp (r A (by simp)) C u
    obtain ⟨xs,hx,e⟩ := ih ht t
    have img := (onto_closed L hd u).1
    refine ⟨T :: xs, chain_cons.mpr ⟨u.1,?_,?_,hx⟩, ?_⟩
    · intro m
      apply ne
      rw [← e, ← img]
      exact List.mem_map_of_mem m
    · intro Z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact p
      · exact connect t.1.1 p ((chain_cons.mp hx).2.2.1 Z hz)
    · rw [List.map_cons, img, e]

theorem lift_chain (h : Chain B ds) :
    ∃ cs, Chain G cs ∧ cs.map (Set.image L.vertex) = ds := by
  cases ds with
  | nil => exact ⟨[], nil_chain G, rfl⟩
  | cons D ds =>
    obtain ⟨C,u⟩ := exists_over L (chain_cons.mp h).1
    obtain ⟨cs,hc,e⟩ := lift_from L h u
    exact ⟨C :: cs,hc,e⟩

end Transfer

/-- Zero is attainable even on an empty graph. -/
def Attains (G : Graph X E) (k : ℕ) : Prop :=
  ∃ cs, Chain G cs ∧ cs.length = k

theorem zero (G : Graph X E) : Attains G 0 :=
  ⟨[], nil_chain G, rfl⟩

theorem length_bound (h : Chain G cs) : cs.length ≤ Fintype.card X := by
  have sub : cs.toFinset ⊆ Finset.univ.image G.component := by
    intro A ha
    have s := (h.1 A (List.mem_toFinset.mp ha)).1
    obtain ⟨x,rfl⟩ := s
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  rw [← List.toFinset_card_of_nodup h.2.1]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_univ))

noncomputable def maximum (G : Graph X E) : ℕ :=
  Nat.findGreatest (Attains G) (Fintype.card X)

theorem maximum_attained (G : Graph X E) : Attains G (maximum G) :=
  Nat.findGreatest_spec (Nat.zero_le _) (zero G)

theorem le_maximum (h : Chain G cs) : cs.length ≤ maximum G :=
  Nat.le_findGreatest (length_bound h) (show Attains G cs.length from ⟨cs,h,rfl⟩)

theorem maximum_bound (G : Graph X E) : maximum G ≤ Fintype.card X := by
  obtain ⟨cs,h,e⟩ := maximum_attained G
  exact e ▸ length_bound h

variable (L : G.Lift B)

include L in
theorem lengths_iff (pos : 0 < rho B) (k : ℕ) : Attains G k ↔ Attains B k := by
  constructor
  · rintro ⟨cs,h,rfl⟩
    exact ⟨_, project L pos h⟩
  · rintro ⟨ds,h,rfl⟩
    obtain ⟨cs,hc,rfl⟩ := lift_chain L h
    exact ⟨cs,hc,(List.length_map _).symm⟩

include L in
theorem maximum_eq (pos : 0 < rho B) : maximum G = maximum B := by
  obtain ⟨ds,hd,d⟩ := (lengths_iff L pos _).mp (maximum_attained G)
  obtain ⟨cs,hc,c⟩ := (lengths_iff L pos _).mpr (maximum_attained B)
  exact le_antisymm (d ▸ le_maximum hd) (c ▸ le_maximum hc)

section Walks
variable {x y z : X} {n m : ℕ}

/-- Full sequence of components at the vertices of a named walk.
Both endpoints are included. A walk of length zero has one vertex. -/
def route {x y : X} {n : ℕ} : G.Walk x y n → List (Set X)
  | .nil a => [G.component a]
  | .cons e p => G.component (G.src e) :: route p

omit [DecidableEq X] in
theorem route_head (p : G.Walk x y n) :
    ∃ t, route p = G.component x :: t := by
  cases p <;> exact ⟨_,rfl⟩

omit [DecidableEq X] in
theorem route_from (p : G.Walk x y n) (h : C ∈ route p) :
    ∃ a ∈ C, G.reach x a := by
  induction p with
  | nil x =>
    have : C = G.component x := List.mem_singleton.mp h
    subst C
    exact ⟨x, ⟨self_reach _ _, self_reach _ _⟩, self_reach _ _⟩
  | cons e p ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨_, ⟨self_reach _ _, self_reach _ _⟩, self_reach _ _⟩
    · obtain ⟨a,ha,q⟩ := ih ht
      exact ⟨a,ha,PeriodSupport.reach_trans G (edge_reach G e) q⟩

omit [DecidableEq X] in
theorem route_order (p : G.Walk x y n) : (route p).Pairwise G.reaches := by
  induction p with
  | nil => simp [route]
  | cons e p ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih⟩
    intro A ha
    obtain ⟨a,mem,h⟩ := route_from p ha
    exact ⟨G.src e, ⟨self_reach _ _,self_reach _ _⟩, a, mem,
      PeriodSupport.reach_trans G (edge_reach G e) h⟩

omit [DecidableEq X] in
theorem prepend (p : G.Walk x y n) (q : G.Walk y z m) :
    ∃ k, ∃ r : G.Walk x z k, (route q).Sublist (route r) := by
  induction p with
  | nil => exact ⟨_,q,List.Sublist.refl _⟩
  | cons e _ ih =>
    obtain ⟨k,r,s⟩ := ih q
    exact ⟨k+1,.cons e r,s.cons _⟩

/-- Starting at any vertex of the first component we can visit the
listed components in order, possibly passing further critical classes. -/
theorem realize_from (h : Chain G (C :: cs)) (hx : x ∈ C) :
    ∃ y n, ∃ p : G.Walk x y n, (C :: cs).Sublist (route p) := by
  induction cs generalizing C x with
  | nil =>
    have e := scc_eq_component (chain_cons.mp h).1.1 hx
    exact ⟨x,0,.nil x,by rw [e]; exact List.Sublist.refl _⟩
  | cons A tail ih =>
    obtain ⟨hc,ne,reach,ht⟩ := chain_cons.mp h
    obtain ⟨a,ha,b,hb,g⟩ := reach A (by simp)
    obtain ⟨i,⟨p⟩⟩ := PeriodSupport.reach_trans G (PeriodSupport.same_scc G hc.1 hx ha) g
    obtain ⟨z,j,q,s⟩ := ih ht hb
    obtain ⟨k,r,t⟩ := prepend p q
    have sub := s.trans t
    obtain ⟨l,e⟩ := route_head r
    rw [← scc_eq_component hc.1 hx] at e
    refine ⟨z,k,r,?_⟩
    rw [e] at sub ⊢
    rcases List.sublist_cons_iff.mp sub with ss | ⟨l',eq,_⟩
    · exact ss.cons₂ C
    · exact (ne (List.mem_cons.mpr (.inl (List.cons.inj eq).1.symm))).elim

/-- Distinct critical components actually visited. Repeated visits count once. -/
noncomputable def visits (p : G.Walk x y n) : List (Set X) :=
  ((route p).filter (fun A => decide (Critical G A))).dedup

theorem mem_visits (p : G.Walk x y n) :
    C ∈ visits p ↔ C ∈ route p ∧ Critical G C := by
  simp [visits]

theorem visits_chain (p : G.Walk x y n) : Chain G (visits p) := by
  have sub : (visits p).Sublist (route p) :=
    (List.dedup_sublist _).trans List.filter_sublist
  exact ⟨fun _ h => ((mem_visits p).mp h).2, List.nodup_dedup _,
    (route_order p).sublist sub⟩

theorem visits_le (p : G.Walk x y n) : (visits p).length ≤ maximum G :=
  le_maximum (visits_chain p)

/-- A prescribed ordered sublist gives a lower bound on the actual count. -/
theorem count_le (h : Chain G cs) (p : G.Walk x y n) (s : cs.Sublist (route p)) :
    cs.length ≤ (visits p).length := by
  rw [← List.toFinset_card_of_nodup h.2.1,
      ← List.toFinset_card_of_nodup (visits_chain p).2.1]
  apply Finset.card_le_card
  intro A ha
  have ht := List.mem_toFinset.mp ha
  exact List.mem_toFinset.mpr ((mem_visits p).mpr ⟨s.subset ht, h.1 A ht⟩)

end Walks

/-- On a nonempty graph the order definition is equivalent to marking
distinct critical components in order along a single finite walk. -/
theorem chain_iff_marks [Nonempty X] :
    Chain G cs ↔ (∀ A ∈ cs, Critical G A) ∧ cs.Nodup ∧
      ∃ x y n, ∃ p : G.Walk x y n, cs.Sublist (route p) := by
  constructor
  · intro h
    refine ⟨h.1,h.2.1,?_⟩
    cases cs with
    | nil =>
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      exact ⟨x,x,0,.nil x,List.nil_sublist _⟩
    | cons A tail =>
      obtain ⟨a,ha⟩ := scc_nonempty (chain_cons.mp h).1.1
      exact ⟨a,realize_from h ha⟩
  · rintro ⟨crit,nd,_,_,_,p,s⟩
    exact ⟨crit,nd,(route_order p).sublist s⟩

/-- The number of marks can be less than the actual number of visits. -/
theorem attains_iff_walk [Nonempty X] (k : ℕ) :
    Attains G k ↔ ∃ x y n, ∃ p : G.Walk x y n, k ≤ (visits p).length := by
  constructor
  · rintro ⟨cs,h,rfl⟩
    obtain ⟨x,y,n,p,s⟩ := (chain_iff_marks.mp h).2.2
    exact ⟨x,y,n,p,count_le h p s⟩
  · rintro ⟨x,y,n,p,le⟩
    have h := visits_chain p
    have s : ((visits p).take k).Sublist (visits p) := List.take_sublist _ _
    exact ⟨_, ⟨fun A m => h.1 A (s.subset m), h.2.1.sublist s, h.2.2.sublist s⟩,
      (List.length_take.trans (min_eq_left le))⟩

/-- At a maximum there is no room for extra distinct critical visits. -/
theorem exact_maximum [Nonempty X] (G : Graph X E) :
    ∃ x y n, ∃ p : G.Walk x y n, (visits p).length = maximum G := by
  obtain ⟨x,y,n,p,le⟩ := (attains_iff_walk _).mp (maximum_attained G)
  exact ⟨x,y,n,p,le_antisymm (visits_le p) le⟩

theorem nonempty_of_pos (h : 0 < rho G) : Nonempty X := by
  by_contra he
  letI : IsEmpty X := ⟨fun x => he ⟨x⟩⟩
  unfold rho at h
  rw [Positive.empty_radius, ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

include L in
/-- Chain and walk transfer. The same attained maximum bounds actual
visits in both graphs. The equivalence at arbitrary k is for at least k. -/
theorem transfer (pos : 0 < rho B) :
    (∀ k, Attains G k ↔ Attains B k) ∧ maximum G = maximum B ∧
    (∀ k : ℕ, (∃ x y n, ∃ p : G.Walk x y n, k ≤ (visits p).length) ↔
      ∃ a b m, ∃ q : B.Walk a b m, k ≤ (visits q).length) ∧
    (∃ x y n, ∃ p : G.Walk x y n, (visits p).length = maximum B) ∧
    (∃ a b m, ∃ q : B.Walk a b m, (visits q).length = maximum B) ∧
    (∀ x y n, ∀ p : G.Walk x y n, (visits p).length ≤ maximum B) ∧
    (∀ a b m, ∀ q : B.Walk a b m, (visits q).length ≤ maximum B) := by
  letI : Nonempty Y := nonempty_of_pos pos
  letI : Nonempty X := nonempty_of_pos (critical_lift L pos).2.1
  have e := maximum_eq L pos
  exact ⟨lengths_iff L pos, e, fun k => (attains_iff_walk k).symm.trans
    ((lengths_iff L pos k).trans (attains_iff_walk k)),
    e ▸ exact_maximum G, exact_maximum B,
    fun _ _ _ p => (visits_le p).trans_eq e, fun _ _ _ q => visits_le q⟩

end P2A.LiftChains
