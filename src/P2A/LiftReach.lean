import P2A.PeriodSupport

/-! Reachability for finite directed multigraph lifts with named edges. -/
namespace P2A.LiftReach
open P2A.Core P2A.PeriodSupport

universe u v w t
variable {V : Type u} {E : Type v} {W : Type w} {F : Type t}
  [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  {G : Graph V E} {B : Graph W F}
  {x y z : V} {a b : W} {C C' : Set V} {D D' : Set W} {n : ℕ}

/-- The edge sequence distinguishes parallel walks. -/
def names {x y : V} {n : ℕ} : G.Walk x y n → List E
  | .nil _ => []
  | .cons e p => e :: names p

theorem self_reach (G : Graph V E) (x : V) : G.reach x x :=
  ⟨0, ⟨.nil x⟩⟩

theorem scc_nonempty (h : G.isSCC C) : C.Nonempty := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, self_reach G x, self_reach G x⟩

/-- A vertex reachable in both directions from a member belongs to the full SCC. -/
theorem mem_of_round_trip (h : G.isSCC C) (hx : x ∈ C)
    (p : G.reach x y) (q : G.reach y x) : y ∈ C := by
  obtain ⟨_, ⟨p⟩⟩ := p
  obtain ⟨_, ⟨q⟩⟩ := q
  exact cut_mem G h hx p q

theorem scc_eq_component (h : G.isSCC C) (hx : x ∈ C) : C = G.component x := by
  ext y
  exact ⟨fun hy => ⟨same_scc G h hx hy, same_scc G h hy hx⟩,
    fun hy => mem_of_round_trip h hx hy.1 hy.2⟩

variable (L : G.Lift B)

/-- Every vertex in C projects into D. -/
def Above (C : Set V) (D : Set W) : Prop := ∀ x ∈ C, L.vertex x ∈ D

/-- Closure for edges over D, allowing exits whose projection leaves D. -/
def ClosedOver (C : Set V) (D : Set W) : Prop :=
  ∀ e, G.src e ∈ C → L.vertex (G.dst e) ∈ D → G.dst e ∈ C

/-- Full upstairs SCC with the two relative conditions. -/
def ClosedLift (C : Set V) (D : Set W) : Prop :=
  G.isSCC C ∧ Above L C D ∧ ClosedOver L C D

theorem project_walk (p : G.Walk x y n) :
    ∃ q : B.Walk (L.vertex x) (L.vertex y) n, names q = (names p).map L.edge := by
  induction p with
  | nil x => exact ⟨.nil _, rfl⟩
  | cons e p ih =>
    rw [L.target e] at ih
    obtain ⟨q, hq⟩ := ih
    rw [L.source e]
    exact ⟨.cons (L.edge e) q, congrArg (List.cons (L.edge e)) hq⟩

theorem project_reach (h : G.reach x y) : B.reach (L.vertex x) (L.vertex y) := by
  obtain ⟨m, ⟨p⟩⟩ := h
  obtain ⟨q, _⟩ := project_walk L p
  exact ⟨m, ⟨q⟩⟩

/-- The starting preimage is specified. The endpoint is supplied by the lift. -/
theorem lift_walk (q : B.Walk a b n) (hx : L.vertex x = a) :
    ∃ y, L.vertex y = b ∧ ∃ p : G.Walk x y n, (names p).map L.edge = names q := by
  induction q generalizing x with
  | nil a => exact ⟨x, hx, .nil x, rfl⟩
  | cons d q ih =>
    obtain ⟨e, ⟨hs, he⟩, _⟩ := L.outgoing x d hx.symm
    subst x
    obtain ⟨y, hy, p, hp⟩ := ih (x := G.dst e) (by rw [L.target, he])
    refine ⟨y, hy, .cons e p, ?_⟩
    simp only [names, List.map_cons, he, hp]

theorem lift_reach (h : B.reach a b) (hx : L.vertex x = a) :
    ∃ y, L.vertex y = b ∧ G.reach x y := by
  obtain ⟨m, ⟨q⟩⟩ := h
  obtain ⟨y, hy, p, _⟩ := lift_walk L q hx
  exact ⟨y, hy, m, ⟨p⟩⟩

theorem above_of_mem (hC : G.isSCC C) (hD : B.isSCC D)
    (hx : x ∈ C) (hv : L.vertex x ∈ D) : Above L C D :=
  fun _ hy => mem_of_round_trip hD hv (project_reach L (same_scc G hC hx hy))
    (project_reach L (same_scc G hC hy hx))

/-- A path between vertices over D cannot leave its preimage and come back. -/
theorem over_of_between (hD : B.isSCC D) (hx : L.vertex x ∈ D) (hz : L.vertex z ∈ D)
    (p : G.reach x y) (q : G.reach y z) : L.vertex y ∈ D :=
  mem_of_round_trip hD hx (project_reach L p)
    (reach_trans B (project_reach L q) (same_scc B hD hz hx))

theorem edge_reach (G : Graph V E) (e : E) : G.reach (G.src e) (G.dst e) :=
  ⟨1, ⟨.cons e (.nil _)⟩⟩

theorem stays (hD : B.isSCC D) (ha : Above L C D) (hc : ClosedOver L C D)
    (hx : x ∈ C) (hy : L.vertex y ∈ D) (h : G.reach x y) : y ∈ C := by
  obtain ⟨m, ⟨p⟩⟩ := h
  induction p with
  | nil => exact hx
  | cons e p ih =>
    have hd := over_of_between L hD (ha _ hx) hy (edge_reach G e) ⟨_, ⟨p⟩⟩
    exact ih (hc e hx hd) hy

/-- Terminality relative to D can also be tested against arbitrary reachability. -/
theorem closedOver_iff (hD : B.isSCC D) (ha : Above L C D) :
    ClosedOver L C D ↔ ∀ x ∈ C, ∀ y, L.vertex y ∈ D → G.reach x y → y ∈ C :=
  ⟨fun hc _ hx _ hy h => stays L hD ha hc hx hy h,
    fun h e hx hy => h _ hx _ hy (edge_reach G e)⟩

/-- In any finite vertex set U, choose a reachable y whose reachable part of U
is minimal in cardinality. Every one of its members can then return to y. -/
theorem minimal_reachable (G : Graph V E) (U : Set V) (hx : x ∈ U) :
    ∃ y ∈ U, G.reach x y ∧ ∀ z ∈ U, G.reach y z → G.reach z y := by
  classical
  let S (a : V) := Finset.univ.filter fun b => b ∈ U ∧ G.reach a b
  have mem (a b : V) : b ∈ S a ↔ b ∈ U ∧ G.reach a b := by simp [S]
  have h : (S x).Nonempty := ⟨x, (mem x x).mpr ⟨hx, self_reach G x⟩⟩
  obtain ⟨y, hy, least⟩ := Finset.exists_min_image (S x) (fun a => (S a).card) h
  obtain ⟨yu, xy⟩ := (mem x y).mp hy
  refine ⟨y, yu, xy, fun z zu yz => ?_⟩
  have sub : S z ⊆ S y := by
    intro t ht
    obtain ⟨tu, zt⟩ := (mem z t).mp ht
    exact (mem y t).mpr ⟨tu, reach_trans G yz zt⟩
  have eq := Finset.eq_of_subset_of_card_le sub
    (least z ((mem x z).mpr ⟨zu, reach_trans G xy yz⟩))
  have back : y ∈ S z := eq.symm ▸ (mem y y).mpr ⟨yu, self_reach G y⟩
  exact ((mem z y).mp back).2

/-- Even a transient starting preimage can reach a closed full component above D. -/
theorem reaches_closed (hD : B.isSCC D) (hx : L.vertex x ∈ D) :
    ∃ C, ClosedLift L C D ∧ ∃ y ∈ C, G.reach x y := by
  obtain ⟨y, hy, xy, back⟩ := minimal_reachable G (L.vertex ⁻¹' D) hx
  have hs : G.isSCC (G.component y) := ⟨y, rfl⟩
  have yy : y ∈ G.component y := ⟨self_reach G y, self_reach G y⟩
  refine ⟨G.component y, ⟨hs, above_of_mem L hs hD yy hy, ?_⟩, y, yy, xy⟩
  intro e he hd
  have yz := reach_trans G he.1 (edge_reach G e)
  exact ⟨yz, back _ hd yz⟩

theorem exists_closed (hD : B.isSCC D) : ∃ C, ClosedLift L C D := by
  obtain ⟨a, ha⟩ := scc_nonempty hD
  obtain ⟨x, rfl⟩ := L.onto a
  obtain ⟨C, hC, _⟩ := reaches_closed L hD (x := x) ha
  exact ⟨C, hC⟩

/-- From every member one can reach a representative of any requested base vertex. -/
theorem reach_fiber (hD : B.isSCC D) (hC : ClosedLift L C D)
    (hx : x ∈ C) (hb : b ∈ D) : ∃ y ∈ C, L.vertex y = b ∧ G.reach x y := by
  obtain ⟨y, hy, xy⟩ := lift_reach L (same_scc B hD (hC.2.1 x hx) hb) (x := x) rfl
  exact ⟨y, stays L hD hC.2.1 hC.2.2 hx (hy.symm ▸ hb) xy, hy, xy⟩

theorem image_eq (hD : B.isSCC D) (hC : ClosedLift L C D) : L.vertex '' C = D := by
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hC.2.1 x hx
  · intro hb
    obtain ⟨x, hx⟩ := scc_nonempty hC.1
    obtain ⟨y, hy, eq, _⟩ := reach_fiber L hD hC hx hb
    exact ⟨y, hy, eq⟩

theorem no_reach (hD : B.isSCC D) (hC : ClosedLift L C D)
    (hC' : ClosedLift L C' D) (ne : C ≠ C') : ¬ G.reaches C C' := by
  rintro ⟨x, hx, y, hy, xy⟩
  have h := stays L hD hC.2.1 hC.2.2 hx (hC'.2.1 y hy) xy
  exact ne ((scc_eq_component hC.1 h).trans (scc_eq_component hC'.1 hy).symm)

/-- First reach the chosen departure vertex downstairs, then lift the route and
finish in the preimage of the destination. No initial terminality is needed. -/
theorem from_any_vertex (hD : B.isSCC D) (hD' : B.isSCC D') (h : B.reaches D D')
    (hx : L.vertex x ∈ D) : ∃ C', ClosedLift L C' D' ∧ ∃ z ∈ C', G.reach x z := by
  obtain ⟨a, ha, b, hb, ab⟩ := h
  have p := reach_trans B (same_scc B hD hx ha) ab
  obtain ⟨y, hy, xy⟩ := lift_reach L p (x := x) rfl
  obtain ⟨C', hc, z, hz, yz⟩ := reaches_closed L hD' (x := y) (hy.symm ▸ hb)
  exact ⟨C', hc, z, hz, reach_trans G xy yz⟩

theorem project_reaches (ha : Above L C D) (ha' : Above L C' D')
    (h : G.reaches C C') : B.reaches D D' := by
  obtain ⟨x, hx, y, hy, xy⟩ := h
  exact ⟨_, ha x hx, _, ha' y hy, project_reach L xy⟩

/-- Existence of a source lift prevents vacuous universal quantification. -/
theorem reverse_of_exists (src : ∃ C, ClosedLift L C D)
    (h : ∀ C, ClosedLift L C D → ∃ C', ClosedLift L C' D' ∧ G.reaches C C') :
    B.reaches D D' := by
  obtain ⟨C, hc⟩ := src
  obtain ⟨C', hc', p⟩ := h C hc
  exact project_reaches L hc.2.1 hc'.2.1 p

/-- The target component may depend on the source component. -/
theorem reaches_iff (hD : B.isSCC D) (hD' : B.isSCC D') :
    B.reaches D D' ↔
      ∀ C, ClosedLift L C D → ∃ C', ClosedLift L C' D' ∧ G.reaches C C' := by
  refine ⟨?_, reverse_of_exists L (exists_closed L hD)⟩
  intro h C hc
  obtain ⟨x, hx⟩ := scc_nonempty hc.1
  obtain ⟨C', hc', z, hz, xz⟩ := from_any_vertex L hD hD' h (x := x) (hc.2.1 _ hx)
  exact ⟨C', hc', x, hx, z, hz, xz⟩

end P2A.LiftReach
