import P2A.BlockComparison
import P2A.InternalWalks
import P2A.TraceGrowth

/-! Critical components of a finite directed multigraph lift. -/
open Matrix Filter P2A.Core P2A.LiftReach
open scoped Matrix.Norms.Operator Classical
namespace P2A.CriticalLift

universe u v w z
variable {X : Type u} {E : Type v} {Y : Type w} {F : Type z}
  [Fintype X] [Fintype E] [Fintype Y] [Fintype F]
  [DecidableEq X] [DecidableEq Y]
  {G : Graph X E} {B : Graph Y F}
  {C C' : Set X} {D D' : Set Y}

/-- Finite real value of the complex spectral radius. -/
noncomputable def rho (G : Graph X E) : ℝ :=
  (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix G.adj)).toReal

/-- Principal block, with the subtype carrying all original multiplicities. -/
noncomputable def inside (G : Graph X E) (C : Set X) : ℝ :=
  (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix
    (BlockComparison.block G C))).toReal

def Critical (G : Graph X E) (C : Set X) : Prop :=
  G.isSCC C ∧ 0 < rho G ∧ inside G C = rho G

theorem inside_induced (G : Graph X E) (C : Set X) :
    inside G C = rho (G.induced C) := by
  unfold rho
  rw [InternalWalks.adj_submatrix]
  rfl

/-- The restricted trace counts only a subsum of the ambient walks.
Taking limsup avoids any requirement that all large lengths occur. -/
theorem inside_le (hC : G.isSCC C) : inside G C ≤ rho G := by
  have lim := NonresetGrowth.total_root G.adj
  rw [inside_induced, rho, rho, ← TraceGrowth.trace_limsup, ← lim.limsup_eq]
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    (isCoboundedUnder_le_of_le atTop (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
    lim.isBoundedUnder_le
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (by positivity)
  apply Nat.cast_le.mpr
  rw [InternalWalks.scc_trace G hC]
  apply Finset.sum_le_sum
  intro x _
  split
  · exact Finset.single_le_sum (f := fun y => (G.adj ^ n) x y)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
  · exact Nat.zero_le _

theorem critical_cyclic (h : Critical G C) : G.cyclic C := by
  by_contra hn
  have z : inside G C = 0 := by
    unfold inside
    rw [(BlockComparison.acyclic_zero h.1 hn).2, ENNReal.toReal_zero]
  exact h.2.1.ne (z.symm.trans h.2.2)

variable (L : G.Lift B)

include L in
theorem ambient : rho G = rho B :=
  LiftRadius.radius_real L

/-- The full SCC hypotheses of the comparison follow from cyclicity. -/
theorem cyclic_compare (hc : G.cyclic C) (hd : B.cyclic D) (a : Above L C D) :
    inside G C ≤ inside B D ∧ (inside G C = inside B D ↔ ClosedOver L C D) := by
  have p := (InternalWalks.cyclic_inputs G hc).2
  have q := (InternalWalks.cyclic_inputs B hd).2
  rw [InternalWalks.adj_submatrix] at p q
  exact BlockComparison.scc_comparison L hc.1 hd.1 a p q

omit [DecidableEq X] [DecidableEq Y] in
theorem project_cyclic (hc : G.cyclic C) : ∃ D, B.cyclic D ∧ Above L C D := by
  obtain ⟨s, x, hx, n, ⟨p⟩⟩ := hc
  let D := B.component (L.vertex x)
  have sd : B.isSCC D := ⟨_, rfl⟩
  have mem : L.vertex x ∈ D := ⟨self_reach _ _, self_reach _ _⟩
  obtain ⟨q, _⟩ := project_walk L p
  exact ⟨D, ⟨sd, _, mem, n, ⟨q⟩⟩, above_of_mem L s sd hx mem⟩

omit [DecidableEq X] [DecidableEq Y] in
/-- Lift one positive return. Closure puts its endpoint in the same
upstairs SCC, which supplies the rest of a positive circuit. -/
theorem closed_cyclic (hd : B.cyclic D) (h : ClosedLift L C D) : G.cyclic C := by
  obtain ⟨s, b, hb, n, ⟨p⟩⟩ := hd
  obtain ⟨x, hx, e⟩ := (show b ∈ L.vertex '' C from (image_eq L s h).symm ▸ hb)
  obtain ⟨y, hy, q, _⟩ := lift_walk L p e
  have mem : y ∈ C := stays L s h.2.1 h.2.2 hx (hy.symm ▸ hb) ⟨_, ⟨q⟩⟩
  exact InternalWalks.cyclic_of_walk G h.1 hx mem (Nat.succ_pos _) q

/-- Every critical upstairs component lies above a critical base class
and is closed there. -/
theorem classify (hc : Critical G C) : ∃ D, Critical B D ∧ ClosedLift L C D := by
  have cy := critical_cyclic hc
  obtain ⟨D, hd, a⟩ := project_cyclic L cy
  obtain ⟨le, iff⟩ := cyclic_compare L cy hd a
  have equal : inside G C = rho B := hc.2.2.trans (ambient L)
  have e := le_antisymm le ((inside_le hd.1).trans equal.ge)
  exact ⟨D, ⟨hd.1, hc.2.1.trans_eq (ambient L), e.symm.trans equal⟩,
    hc.1, a, iff.mp e⟩

theorem critical_iff_closed (hd : Critical B D) (a : Above L C D) :
    Critical G C ↔ ClosedLift L C D := by
  have d := critical_cyclic hd
  constructor
  · intro h
    exact ⟨h.1, a, (cyclic_compare L (critical_cyclic h) d a).2.mp
      (h.2.2.trans ((ambient L).trans hd.2.2.symm))⟩
  · intro h
    have e := (cyclic_compare L (closed_cyclic L d h) d a).2.mpr h.2.2
    exact ⟨h.1, hd.2.1.trans_eq (ambient L).symm,
      e.trans (hd.2.2.trans (ambient L).symm)⟩

/-- Preimage of the base vertex set. The induced graph keeps precisely
the edge names that project to internal edges. -/
def over (L : G.Lift B) (D : Set Y) : Set X := L.vertex ⁻¹' D

omit [DecidableEq X] [DecidableEq Y] in
theorem internal_iff (D : Set Y) (e : E) :
    G.internal (over L D) e ↔ B.internal D (L.edge e) := by
  change (L.vertex (G.src e) ∈ D ∧ L.vertex (G.dst e) ∈ D) ↔ _
  rw [L.source, L.target]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem convex (s : B.isSCC D) : InternalWalks.ReachConvex G (over L D) :=
  fun _ _ _ hx hz p q => over_of_between L s hx hz p q

section Restriction
omit [DecidableEq Y]

theorem reach_iff (s : B.isSCC D) (x y : over L D) :
    (G.induced (over L D)).reach x y ↔ G.reach x.val y.val := by
  unfold Graph.reach
  refine exists_congr fun n => ?_
  rw [← InternalWalks.pow_pos_iff, ← InternalWalks.pow_pos_iff,
    InternalWalks.pow_apply_induced G _ (convex L s)]

theorem component_image (s : B.isSCC D) (x : over L D) :
    Subtype.val '' ((G.induced (over L D)).component x) = G.component x.val := by
  ext y
  constructor
  · rintro ⟨z, ⟨p, q⟩, rfl⟩
    exact ⟨(reach_iff L s x z).mp p, (reach_iff L s z x).mp q⟩
  · rintro ⟨p,q⟩
    let z : over L D := ⟨y, convex L s x.property x.property p q⟩
    exact ⟨z, ⟨(reach_iff L s x z).mpr p, (reach_iff L s z x).mpr q⟩, rfl⟩

/-- Restricted SCCs are precisely full SCCs lying over D. -/
theorem scc_iff (s : B.isSCC D) (S : Set (over L D)) :
    (G.induced (over L D)).isSCC S ↔ G.isSCC (Subtype.val '' S) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val, component_image L s x⟩
  · intro h
    obtain ⟨_, ⟨x,hx,rfl⟩⟩ := scc_nonempty h
    exact ⟨x, Set.image_injective.mpr Subtype.val_injective
      ((scc_eq_component h ⟨x,hx,rfl⟩).trans (component_image L s x).symm)⟩

/-- Terminality in a graph means an SCC with no exit by a directed path. -/
def Terminal (G : Graph X E) (C : Set X) : Prop :=
  G.isSCC C ∧ ∀ x ∈ C, ∀ y, G.reach x y → y ∈ C

/-- A full vertex set viewed as the image of a terminal SCC of the
actual graph induced on all vertices over D. -/
def TerminalOver (L : G.Lift B) (C : Set X) (D : Set Y) : Prop :=
  ∃ S : Set (over L D), Terminal (G.induced (over L D)) S ∧ Subtype.val '' S = C

theorem terminal_iff (s : B.isSCC D) :
    TerminalOver L C D ↔ ClosedLift L C D := by
  constructor
  · rintro ⟨S, ⟨hS, terminal⟩, rfl⟩
    have a : Above L (Subtype.val '' S) D := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    refine ⟨(scc_iff L s S).mp hS, a, (closedOver_iff L s a).mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ y hy p
    let z : over L D := ⟨y, hy⟩
    exact ⟨z, terminal x hx z ((reach_iff L s x z).mpr p), rfl⟩
  · rintro ⟨hc,a,closed⟩
    let S : Set (over L D) := Subtype.val ⁻¹' C
    have e : Subtype.val '' S = C :=
      Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x,a x hx⟩,rfl⟩)
    refine ⟨S, ⟨(scc_iff L s S).mpr (by rw [e]; exact hc), ?_⟩, e⟩
    intro x hx y p
    exact (closedOver_iff L s a).mp closed _ hx _ y.property ((reach_iff L s x y).mp p)

end Restriction

def CriticalOver (L : G.Lift B) (C : Set X) (D : Set Y) : Prop :=
  Critical G C ∧ Above L C D

theorem over_iff (hd : Critical B D) : CriticalOver L C D ↔ ClosedLift L C D :=
  ⟨fun h => (critical_iff_closed L hd h.2).mp h.1,
   fun h => ⟨(critical_iff_closed L hd h.2.1).mpr h, h.2.1⟩⟩

theorem critical_terminal (hd : Critical B D) :
    CriticalOver L C D ↔ TerminalOver L C D :=
  (over_iff L hd).trans (terminal_iff L hd.1).symm

theorem onto_closed (hd : Critical B D) (h : CriticalOver L C D) :
    L.vertex '' C = D ∧ ClosedOver L C D := by
  have t := (over_iff L hd).mp h
  exact ⟨image_eq L hd.1 t, t.2.2⟩

theorem exists_over (hd : Critical B D) : ∃ C, CriticalOver L C D := by
  obtain ⟨C,h⟩ := exists_closed L hd.1
  exact ⟨C,(over_iff L hd).mpr h⟩

theorem separate (hd : Critical B D) (h : CriticalOver L C D)
    (h' : CriticalOver L C' D) (ne : C ≠ C') : ¬ G.reaches C C' :=
  no_reach L hd.1 ((over_iff L hd).mp h) ((over_iff L hd).mp h') ne

theorem every_source (hd : Critical B D) (hd' : Critical B D') :
    B.reaches D D' ↔
      ∀ C, CriticalOver L C D → ∃ C', CriticalOver L C' D' ∧ G.reaches C C' := by
  simp only [over_iff L hd, over_iff L hd']
  exact reaches_iff L hd.1 hd'.1

/-- The active Lift statement. In the last clause each source may
have a different target. Separation is only asserted for critical lifts. -/
theorem critical_lift (pos : 0 < rho B) :
    rho G = rho B ∧ 0 < rho G ∧
    (∀ C, Critical G C → ∃ D, Critical B D ∧ CriticalOver L C D) ∧
    (∀ D, Critical B D →
      (∃ C, CriticalOver L C D) ∧
      (∀ C, CriticalOver L C D ↔ TerminalOver L C D) ∧
      (∀ C, CriticalOver L C D → L.vertex '' C = D ∧ ClosedOver L C D) ∧
      (∀ C C', CriticalOver L C D → CriticalOver L C' D → C ≠ C' → ¬ G.reaches C C')) ∧
    (∀ D D', Critical B D → Critical B D' → D ≠ D' →
      (B.reaches D D' ↔
        ∀ C, CriticalOver L C D → ∃ C', CriticalOver L C' D' ∧ G.reaches C C')) := by
  refine ⟨ambient L, pos.trans_eq (ambient L).symm, ?_, ?_, ?_⟩
  · intro C hc
    obtain ⟨D,hd,h⟩ := classify L hc
    exact ⟨D,hd,(over_iff L hd).mpr h⟩
  · intro D hd
    exact ⟨exists_over L hd, fun _ => critical_terminal L hd,
      fun _ => onto_closed L hd, fun _ _ => separate L hd⟩
  · exact fun _ _ hd hd' _ => every_source L hd hd'

end P2A.CriticalLift
