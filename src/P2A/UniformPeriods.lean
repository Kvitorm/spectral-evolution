import P2A.PowerCClosure
import P2A.ConvexClient

/-! First-row projection at an arbitrary compatible stack depth.
All periods count edges, including loops of length one. -/
namespace P2A.UniformPeriods

open P2A.Core P2A.PeriodSupport P2A.CriticalLift
open P2A.CriticalSequence (R c)
open P2A.LayerMultiplicity (m)
open P2A.RingTrace (collisionSeq)
open Filter Asymptotics
open scoped Classical Matrix.Norms.Operator P2A.TopTransport

universe u v w z
variable {V : Type u} {E : Type v} {W : Type w} {F : Type z}
  [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  {G : Graph V E} {B : Graph W F}

/-- Every return projects to a return of the same positive length. -/
theorem divides (L : G.Lift B) {C : Set V} {D : Set W}
    (above : LiftReach.Above L C D) : period B D ∣ period G C := by
  apply Nat.dvd_setGcd_iff.mpr
  rintro n ⟨x,hx,pos,⟨p⟩⟩
  obtain ⟨q,_⟩ := LiftReach.project_walk L p
  exact period_dvd B (above x hx) ⟨pos,⟨q⟩⟩

variable [DecidableEq V] [DecidableEq W]

/-- The target component is literally the image of the source component. -/
noncomputable def project (L : G.Lift B) (C : {S // Critical G S}) :
    {D // Critical B D} :=
  ⟨L.vertex '' C.val, by
    obtain ⟨D,hd,h⟩ := classify L C.property
    rw [LiftReach.image_eq L hd.1 h]
    exact hd⟩

theorem onto (L : G.Lift B) : Function.Surjective (project L) := by
  intro D
  obtain ⟨C,h⟩ := exists_over L D.property
  exact ⟨⟨C,h.1⟩,Subtype.ext (onto_closed L D.property h).1⟩

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The unique retained row has zero-based index t-j. -/
noncomputable def row (t : Depth) (j : Layer t) :
    (IntervalLift.restricted f t ⟨1⟩ (t.val-j.val)
      (le_trans (Nat.add_le_add_left j.pos (t.val-j.val)) (le_of_eq (Nat.sub_add_cancel j.le)))).Lift
      (Cascade.machine f ⟨1⟩).pairGraph :=
  IntervalLift.lift f t ⟨1⟩ (t.val-j.val)
    (le_trans (Nat.add_le_add_left j.pos (t.val-j.val)) (le_of_eq (Nat.sub_add_cancel j.le)))

theorem first_dvd (t : Depth) (j : Layer t)
    (C : {S // Critical (IntervalLift.restricted f t ⟨1⟩ (t.val-j.val)
      (le_trans (Nat.add_le_add_left j.pos (t.val-j.val)) (le_of_eq (Nat.sub_add_cancel j.le)))) S}) :
    period (Cascade.machine f ⟨1⟩).pairGraph (project (row f t j) C).val ∣
      period (IntervalLift.restricted f t ⟨1⟩ (t.val-j.val)
        (le_trans (Nat.add_le_add_left j.pos (t.val-j.val)) (le_of_eq (Nat.sub_add_cancel j.le)))) C.val := by
  apply divides (row f t j)
  exact fun x hx => ⟨x,hx,rfl⟩

open P2A.ComponentSum

/-- Count all the critical components of a graph, by treating it as a single level. -/
theorem count_all (G : Graph V E) (pos : 0 < rho G) :
    Fintype.card {C // Critical G C} =
      ((IntegerFactor.factor G.adj).map (Int.castRingHom ℂ)).rootMultiplicity (rho G : ℂ) := by
  let r : V → ℕ := fun _ => 0
  have hr : ∀ ⦃x y⦄, G.reach x y → r y ≤ r x := fun _ _ _ => le_rfl
  let e : {S // Critical G S} ≃
      {D : LevelClasses G r 0 // inside G D.val.val = rho G} :=
    { toFun := fun S => ⟨⟨⟨S.val,critical_cyclic S.property⟩,fun _ _ => rfl⟩,S.property.2.2⟩
      invFun := fun D => ⟨D.val.val.val,D.val.val.property.1,pos,D.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq : IntegerFactor.factor (G.induced {x | r x = 0}).adj =
      IntegerFactor.factor G.adj := by
    apply IntegerFactor.factor_eq
    intro n _
    rw [InternalWalks.level_trace G r hr 0 n]
    simp [r, Matrix.trace, Matrix.diag_apply]
  have h := LevelCriticalCount.level_rootMultiplicity G r hr 0 pos
  rw [eq] at h
  exact (Fintype.card_congr e).trans h.symm

/-- All-width multiplicities follow from the p=1 sample, with the trivial
depth handled without applying a theorem that requires at least two copies. -/
theorem layer_equal {T : ℕ} (hR : 0 < R f)
    (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n))
    (x : ℂ) (hx : ‖x‖ = R f) (j : ℕ) (hj : 1 ≤ j) (le : j ≤ T) :
    m f j x = m f 1 x := by
  by_cases h : 2 ≤ T
  · exact ((PowerCClosure.peripheral_data f hR (p:=1) (by decide) h
      (show T = 1*T by simp) small).1 x hx j hj le).1
  · rw [show j = 1 by omega]

section LayerData
variable (t : Depth) (j : Layer t)
local notation "Base" => Machine.pairGraph (Cascade.machine f (Depth.mk 1))
local notation "Cut" => IntervalLift.restricted f t (Depth.mk 1) (Depth.val t - Layer.val j)
  (le_trans (Nat.add_le_add_left (Layer.pos j) _) (le_of_eq (Nat.sub_add_cancel (Layer.le j))))

/-- The factor of the projected source graph is H_j, at every ambient depth. -/
theorem row_factor : IntegerFactor.factor (Cut).adj = LayerTrace.H f j.val := by
  have ht : 0 < t.val := j.pos.trans_le j.le
  refine Eq.trans ?_ (LayerTrace.factor_level f t ht j)
  apply IntegerFactor.factor_eq
  intro n hn
  refine Eq.trans ?_ (TopTransport.level_trace f t ht j n hn).symm
  apply TopTransport.trace_congr (Cascade.machine f t).pairGraph
  ext q
  rw [ConvexClient.mem_interval]
  change (t.val-j.val ≤ (CyclicLayer.first f t q).val ∧ (CyclicLayer.first f t q).val < t.val-j.val+1) ↔ t.val - (CyclicLayer.first f t q).val = j.val
  have pos := j.pos
  have le := j.le
  omega

/-- The two sides of the same lift have the required critical counts. -/
theorem row_counts (hR : 0 < R f) :
    Fintype.card {S // Critical (Cut) S} = c f j.val ∧
    Fintype.card {D // Critical Base D} = c f 1 := by
  have hb : rho Base = R f := (StackLevelCount.ambient_radius f ⟨1⟩ (by decide)).symm
  have hg : rho (Cut) = R f := (ambient (row f t j)).trans hb
  constructor
  · rw [count_all _ (hR.trans_eq hg.symm),row_factor f t j,hg]
    rfl
  · let one : Depth := ⟨1⟩
    let i : Layer one := ⟨1,Nat.zero_lt_one,le_rfl⟩
    have e : {S // Critical Base S} ≃
        {S // Critical Base S ∧ AtLevel (fun x => (CyclicLayer.layer f one x).val) 1 S} :=
      { toFun := fun S => ⟨S.val,S.property,fun x _ =>
          le_antisymm (CyclicLayer.layer f one x).le (CyclicLayer.layer f one x).pos⟩
        invFun := fun S => ⟨S.val,S.property.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (ConvexClient.counts f hR one Nat.zero_lt_one i).1

/-- Every base critical class has exactly one critical lift in this layer. -/
theorem unique_row {T : ℕ} (hR : 0 < R f)
    (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n))
    (le : j.val ≤ T) : Function.Bijective (project (row f t j)) := by
  obtain ⟨hg,hb⟩ := row_counts f t j hR
  have hm := layer_equal f hR small (R f : ℂ)
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]) j.val j.pos le
  have eq := hg.trans (hm.trans hb.symm)
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto _,eq⟩

end LayerData

/-- The finite-sum argument alone needs no spectral classification. -/
theorem rigid (L : G.Lift B) (bij : Function.Bijective (project L))
    (total : (∑ C : {S // Critical G S}, period G C.val) =
      ∑ D : {S // Critical B S}, period B D.val)
    (C : {S // Critical G S}) :
    period G C.val = period B (project L C).val := by
  let e := Equiv.ofBijective (project L) bij
  let a := fun X : {S // Critical G S} => period B (project L X).val
  let b := fun X : {S // Critical G S} => period G X.val
  have eq : ∑ X, a X = ∑ X, b X :=
    (Equiv.sum_comp e (fun D => period B D.val)).trans total.symm
  have le : ∀ X, a X ≤ b X := by
    intro X
    have dvd : a X ∣ b X := divides L (fun x hx => ⟨x,hx,rfl⟩ :
      LiftReach.Above L X.val (project L X).val)
    exact Nat.le_of_dvd (period_pos G (critical_cyclic X.property)) dvd
  change b C = a C
  by_contra hn
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun X _ => le X)
    ⟨C,Finset.mem_univ C,lt_of_le_of_ne (le C) (Ne.symm hn)⟩
  exact strict.ne eq

/-- The still explicit peripheral spectrum interface. A period d contributes
d phases counted with multiplicity, by a rule common to all layers. -/
def Spectrum (f : Rule A) (T : ℕ) (weight : ℕ → ℂ → ℕ) : Prop :=
  (∀ s : Finset ℕ, ∃ Z : Finset ℂ, (∀ x ∈ Z, ‖x‖ = R f) ∧
    ∀ d ∈ s, ∑ x ∈ Z, weight d x = d) ∧
  (∀ x : ℂ, ‖x‖ = R f → m f 1 x =
    ∑ D : {S // Critical (Cascade.machine f ⟨1⟩).pairGraph S},
      weight (period (Cascade.machine f ⟨1⟩).pairGraph D.val) x) ∧
  ∀ (t : Depth) (j : Layer t), j.val ≤ T → ∀ x : ℂ, ‖x‖ = R f →
    m f j.val x = ∑ C : {S // Critical (IntervalLift.restricted f t ⟨1⟩ (t.val-j.val)
      (le_trans (Nat.add_le_add_left j.pos (t.val-j.val)) (le_of_eq (Nat.sub_add_cancel j.le)))) S},
        weight (period (IntervalLift.restricted f t ⟨1⟩ (t.val-j.val)
          (le_trans (Nat.add_le_add_left j.pos (t.val-j.val)) (le_of_eq (Nat.sub_add_cancel j.le)))) C.val) x


/-- The aggregate formula reduces to a statement only on individual
critical blocks. Cyclic but subcritical blocks contribute nothing. -/
theorem block_sum (G : Graph V E) (pos : 0 < rho G) (weight : ℕ → ℂ → ℕ)
    (x : ℂ) (hx : ‖x‖ = rho G)
    (blocks : ∀ S : Set V, Critical G S →
      ((IntegerFactor.factor (G.induced S).adj).map (Int.castRingHom ℂ)).rootMultiplicity x =
        weight (period G S) x) :
    ((IntegerFactor.factor G.adj).map (Int.castRingHom ℂ)).rootMultiplicity x =
      ∑ C : {S // Critical G S}, weight (period G C.val) x := by
  let r : V → ℕ := fun _ => 0
  have hr : ∀ ⦃a b⦄, G.reach a b → r b ≤ r a := fun _ _ _ => le_rfl
  have eq : IntegerFactor.factor (G.induced {a | r a = 0}).adj =
      IntegerFactor.factor G.adj := by
    apply IntegerFactor.factor_eq
    intro n _
    rw [InternalWalks.level_trace G r hr 0 n]
    simp [r, Matrix.trace, Matrix.diag_apply]
  have h := LevelCriticalCount.rootMultiplicity_sum G r hr 0 x
  rw [eq] at h
  let emb : {S // Critical G S} → LevelClasses G r 0 :=
    fun S => ⟨⟨S.val,critical_cyclic S.property⟩,fun _ _ => rfl⟩
  rw [h]
  symm
  apply Fintype.sum_of_injective emb
  · intro S D same
    exact Subtype.ext (congrArg (fun a : LevelClasses G r 0 => a.val.val) same)
  · intro D miss
    let S := D.val.val
    have ne : inside G S ≠ rho G := by
      intro e
      exact miss ⟨⟨S,D.val.property.1,pos,e⟩,rfl⟩
    have lt := lt_of_le_of_ne (inside_le D.val.property.1) ne
    rw [inside_induced] at lt
    rw [CriticalRoot.factor_rootMultiplicity _ (norm_pos_iff.mp (hx.symm ▸ pos))]
    apply Polynomial.rootMultiplicity_eq_zero
    intro root
    have mem := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr root
    have ub := TraceGrowth.root_bound _ x mem
    exact (not_lt_of_ge ub) (lt.trans_eq hx.symm)
  · intro D
    exact (blocks D.val D.property).symm

/-- It suffices to supply one common finite phase set for each period, with
its cardinality and the simple-root formula on the critical blocks alone. -/
theorem of_blocks {T : ℕ} (hR : 0 < R f) (Z : ℕ → Finset ℂ)
    (size : ∀ d, (Z d).card = d)
    (circle : ∀ d, ∀ x ∈ Z d, ‖x‖ = R f)
    (blocks : ∀ (X Y : Type u) [Fintype X] [Fintype Y] [DecidableEq X]
      (G : Graph X Y), rho G = R f → ∀ S, Critical G S →
      ∀ x : ℂ, ‖x‖ = R f →
        ((IntegerFactor.factor (G.induced S).adj).map (Int.castRingHom ℂ)).rootMultiplicity x =
          if x ∈ Z (period G S) then 1 else 0) :
    Spectrum f T (fun d x => if x ∈ Z d then 1 else 0) := by
  have hb : rho (Cascade.machine f ⟨1⟩).pairGraph = R f :=
    (StackLevelCount.ambient_radius f ⟨1⟩ (by decide)).symm
  refine ⟨?_,?_,?_⟩
  · intro s
    refine ⟨s.biUnion Z,?_,?_⟩
    · intro x hx
      obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hx
      exact circle d x hd
    · intro d hd
      have e : (s.biUnion Z).filter (fun x => x ∈ Z d) = Z d := by
        ext x
        exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨d,hd,h⟩,h⟩⟩
      rw [← Finset.sum_filter, e]
      simp [size]
  · intro x hx
    have fact : IntegerFactor.factor (Cascade.machine f ⟨1⟩).pairGraph.adj =
        LayerTrace.H f 1 := by
      rw [← (show LayerTrace.P f 1 = LayerTrace.H f 1 from by
        simpa [LayerTrace.P_zero] using LayerTrace.P_succ f 0)]
      rw [LayerTrace.P_pos f 1 (by decide)]
      exact IntegerFactor.factor_eq _ _ fun n hn =>
        (StackLevelCount.ambient_trace f ⟨1⟩ (by decide) n hn).symm
    unfold m
    rw [← fact]
    exact block_sum _ (hR.trans_eq hb.symm) (fun d y => if y ∈ Z d then 1 else 0)
      x (hx.trans hb.symm) (fun S hs => blocks _ _ _ hb S hs x hx)
  · intro t j _ x hx
    have hg := (ambient (row f t j)).trans hb
    unfold m
    rw [← row_factor f t j]
    exact block_sum _ (hR.trans_eq hg.symm) (fun d y => if y ∈ Z d then 1 else 0)
      x (hx.trans hg.symm) (fun S hs => blocks _ _ _ hg S hs x hx)

section Transfer
variable {T : ℕ} {weight : ℕ → ℂ → ℕ} (t : Depth) (j : Layer t)
local notation "Base" => Machine.pairGraph (Cascade.machine f (Depth.mk 1))
local notation "Cut" => IntervalLift.restricted f t (Depth.mk 1) (Depth.val t - Layer.val j)
  (le_trans (Nat.add_le_add_left (Layer.pos j) _) (le_of_eq (Nat.sub_add_cancel (Layer.le j))))

/-- Use a single finite set covering both finite period lists. -/
theorem total_period (law : Spectrum f T weight) (le : j.val ≤ T)
    (same : ∀ x : ℂ, ‖x‖ = R f → m f j.val x = m f 1 x) :
    (∑ C : {S // Critical (Cut) S}, period (Cut) C.val) =
      ∑ D : {S // Critical Base S}, period Base D.val := by
  let a := fun C : {S // Critical (Cut) S} => period (Cut) C.val
  let b := fun D : {S // Critical Base S} => period Base D.val
  suffices transfer : ∀ {X Y : Type u} [Fintype X] [Fintype Y] (g : X → ℕ) (h : Y → ℕ),
      (∀ x : ℂ, ‖x‖ = R f → (∑ i, weight (g i) x) = ∑ i, weight (h i) x) →
      (∑ i, g i) = ∑ i, h i from
    transfer a b (fun x hx => (law.2.2 t j le x hx).symm.trans
      ((same x hx).trans (law.2.1 x hx)))
  intro X Y _ _ g h same'
  obtain ⟨Z,circle,card⟩ := law.1 (Finset.univ.image g ∪ Finset.univ.image h)
  calc
    ∑ i, g i = ∑ i, ∑ x ∈ Z, weight (g i) x :=
      Finset.sum_congr rfl fun i hi =>
        (card (g i) (Finset.mem_union_left _ (Finset.mem_image_of_mem g hi))).symm
    _ = ∑ i, ∑ x ∈ Z, weight (h i) x := by
      rw [Finset.sum_comm]
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x hx => (same' x (circle x hx)).symm
    _ = ∑ i, h i :=
      Finset.sum_congr rfl fun i hi =>
        card (h i) (Finset.mem_union_right _ (Finset.mem_image_of_mem h hi))

/-- Matched means bijective on critical classes, with no period inflation. -/
def Matched : Prop :=
  Function.Bijective (project (row f t j)) ∧
    ∀ C : {S // Critical (Cut) S},
      period (Cut) C.val = period Base (project (row f t j) C).val

theorem forward (hR : 0 < R f) (law : Spectrum f T weight)
    (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n))
    (le : j.val ≤ T) : Matched f t j := by
  have bij := unique_row f t j hR small le
  exact ⟨bij,rigid (row f t j) bij (total_period f t j law le
    (fun x hx => layer_equal f hR small x hx j.val j.pos le))⟩
end Transfer

/-- Matching at depth T suffices for the reverse implication. -/
theorem reverse {T : ℕ} {weight : ℕ → ℂ → ℕ} (hT : 1 ≤ T)
    (hR : 0 < R f) (law : Spectrum f T weight)
    (matchT : ∀ j : Layer ⟨T⟩, Matched f ⟨T⟩ j) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) := by
  apply (CollisionPeripheral.real_iff f hR T 1 T hT Nat.zero_lt_one).mpr
  intro x hx
  have compare (t : Depth) (j : Layer t) (le : j.val ≤ T)
      (h : Matched f t j) : m f j.val x = m f 1 x := by
    obtain ⟨bij,eq⟩ := h
    have transfer {X Y I J : Type u} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
        [DecidableEq X] [DecidableEq Y] {U : Graph X I} {D : Graph Y J}
        (L : U.Lift D) (bij' : Function.Bijective (project L))
        (eq' : ∀ a : {S // Critical U S}, period U a.val = period D (project L a).val) :
        (∑ a : {S // Critical U S}, weight (period U a.val) x) =
          ∑ b : {S // Critical D S}, weight (period D b.val) x := by
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.ofBijective _ bij')
        (fun b => weight (period D b.val) x))
      exact Finset.sum_congr rfl fun a _ => congrArg (fun d => weight d x) (eq' a)
    exact (law.2.2 t j le x hx).trans
      ((transfer (row f t j) bij eq).trans (law.2.1 x hx).symm)
  have same : ∀ i ∈ Finset.range T, m f (i+1) x = m f 1 x := by
    intro i hi
    let j : Layer ⟨T⟩ := ⟨i+1,Nat.succ_pos i,Finset.mem_range.mp hi⟩
    exact compare ⟨T⟩ j j.le (matchT j)
  rw [LayerMultiplicity.depthMultiplicity_sum, LayerMultiplicity.depthMultiplicity_sum,
    Finset.sum_congr rfl same]
  simp

/-- A single exponential rate works at all positive depths up to T. -/
theorem errors {T : ℕ} (hT : 1 ≤ T) (hR : 0 < R f)
    (small : (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < R f ∧ ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (fun n : ℕ => (collisionSeq f ⟨r⟩ n : ℝ) -
        (r:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =O[atTop] (fun n => θ ^ n) := by
  by_cases h : 2 ≤ T
  · obtain ⟨θ,_,pos,lt,_,all⟩ := PowerCClosure.powerC f hR (p:=1)
      (by decide) h (show T = 1*T by simp) small
    exact ⟨θ,pos,lt,fun r hr le => (all r hr le).2⟩
  · refine ⟨R f/2,half_pos hR,half_lt_self hR,?_⟩
    intro r hr le
    rw [show r = 1 by omega]
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards with n
    simp
    positivity

/-- Conditional equivalence at every positive T, including the one-layer case. -/
theorem uniform_iff {T : ℕ} {weight : ℕ → ℂ → ℕ} (hT : 1 ≤ T)
    (hR : 0 < R f) (law : Spectrum f T weight) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) ↔
    ∀ (t : Depth) (j : Layer t), j.val ≤ T → Matched f t j :=
  ⟨fun small t j le => forward f t j hR law small le,
   fun all => reverse f hT hR law (fun j => all ⟨T⟩ j j.le)⟩

end P2A.UniformPeriods
