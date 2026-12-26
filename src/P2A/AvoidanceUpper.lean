import P2A.RingMerger
import P2A.CollisionRay
import P2A.AmbiguityUnion
import P2A.LabelsClosure
import P2A.JointTransfer

open P2A.Core P2A.TwoSidedLabels P2A.SoficPresentation P2A.CriticalLift
open P2A.BlockEntropyLimit P2A.JointTransfer P2A.LabelsClosure
open Filter Asymptotics
open scoped Classical Topology

/-! Critical avoidance implies a uniform smaller exponential for centered
bins. Repetition is used only for output containment. -/
namespace P2A.AvoidanceUpper

universe u v w
variable {A : Type u} {V : Type v} {E : Type w}

def extendRing (n : Width) (x : RingConfig A n) : Line A :=
  fun i => x (phase n.pos i)

theorem marked (n : Width) (x : RingConfig A n) :
    Collar.readBlock n.val (extendRing n x) 0 = x := by
  funext i
  simp only [Collar.readBlock, extendRing, zero_add, phase_nat n.pos i.val i.isLt]

theorem phase_cast {m : ℕ} (hm : 0 < m) (i : ℤ) :
    ((phase hm i).val : ℤ) = i % (m : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg i (by omega : (m : ℤ) ≠ 0))

theorem phase_match (n : Width) {m : ℕ} (hm : 0 < m) (hd : n.val ∣ m)
    (a i : ℤ) : phase n.pos (a + (phase hm (i-a)).val) = phase n.pos i := by
  have h : (m : ℤ) ∣ (i-a) - ((phase hm (i-a)).val : ℤ) := by
    rw [phase_cast]
    exact ⟨(i-a) / (m : ℤ), by linarith [Int.emod_add_mul_ediv (i-a) (m : ℤ)]⟩
  have h' : (n.val : ℤ) ∣ i - (a + ((phase hm (i-a)).val : ℤ)) := by
    rw [← sub_sub]
    exact dvd_trans (by exact_mod_cast hd : (n.val : ℤ) ∣ (m : ℤ)) h
  have eq : (a + ((phase hm (i-a)).val : ℤ)) % (n.val : ℤ) = i % (n.val : ℤ) :=
    Int.modEq_iff_dvd.mpr h'
  apply Fin.ext
  exact congrArg Int.toNat eq

theorem ring_step [Fintype A] (f : Rule A) (n : Width) (x : RingConfig A n) :
    f.onLine (extendRing n x) = extendRing n (f.onRing n x) := by
  funext i
  unfold Rule.onLine extendRing Rule.onRing
  refine congrArg (fun s => f.perm s (x (phase n.pos i))) ?_
  funext j
  apply congrArg x
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [phase_cast, Int.natCast_emod, Nat.cast_add, Nat.cast_add, phase_cast, Nat.cast_one]
  rw [add_assoc, add_assoc, Int.emod_add_emod]

theorem ring_iterate [Fintype A] (f : Rule A) (n : Width) (x : RingConfig A n) (j : ℕ) :
    f.lineAt ⟨j⟩ (extendRing n x) = extendRing n ((f.onRing n)^[j] x) := by
  change f.onLine^[j] _ = _
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ring_step]

theorem descend_period (n : Width) (x : Line A) (h : shift n.val x = x) :
    extendRing n (Collar.readBlock n.val x 0) = x := by
  have step (i : ℤ) : x (i + n.val) = x i := congrFun h i
  have many (i k : ℤ) : x (i + (n.val : ℤ) * k) = x i := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, ← add_assoc, step, ih]
    | pred k ih =>
      rw [← ih, ← step (i + (n.val : ℤ) * (-(k : ℤ) - 1))]
      congr 1
      ring
  funext i
  simp only [extendRing, Collar.readBlock, zero_add, phase_cast]
  exact ((many (i % (n.val : ℤ)) (i / (n.val : ℤ))).symm.trans
    (congrArg x (Int.emod_add_mul_ediv i (n.val : ℤ))))

section Rays
variable [Fintype V] [Fintype E] (G : Graph V E) (vtx : ℕ → V) (e : ℕ → E)
    (hs : ∀ i, G.src (e i) = vtx (i+1)) (ht : ∀ i, G.dst (e i) = vtx i)

include hs ht in
theorem ray_walk (s m : ℕ) :
    Nonempty (G.Walk (vtx (s+m)) (vtx s) m) := by
  induction m with
  | zero => exact ⟨.nil _⟩
  | succ m ih =>
    rw [← Nat.add_assoc, ← hs (s+m)]
    rw [← ht (s+m)] at ih
    exact ⟨.cons (e (s+m)) ih.some⟩

include hs ht in
theorem close_ray (label : E → A) (n : Width) (y : RingConfig A n) (a : ℤ)
    (lab : ∀ i : ℕ, label (e i) = extendRing n y (a + i + 1))
    (s m : ℕ) (hm : 0 < m) (hd : n.val ∣ m) (cl : vtx (s+m) = vtx s) :
    ∃ D : Set V, G.cyclic D ∧ ∃ p : BiPath (G.induced D),
      spatial (G.induced D) (fun b => label b.val) p = extendRing n y ∧
      ∀ k : ℤ, p.val (k + m) = p.val k := by
  let D := G.component (vtx s)
  have cyc : G.cyclic D := by
    have q := ray_walk G vtx e hs ht s m
    rw [cl] at q
    have self : G.reach (vtx s) (vtx s) := ⟨m,q⟩
    refine ⟨⟨vtx s,rfl⟩, vtx s, ⟨self,self⟩, m-1,?_⟩
    rwa [Nat.sub_add_cancel hm]
  have mem (j : ℕ) (hj : j ≤ m) : vtx (s+j) ∈ D := by
    have q := ray_walk G vtx e hs ht (s+j) (m-j)
    rw [show s+j+(m-j) = s+m by omega, cl] at q
    exact ⟨⟨m-j,q⟩, ⟨j,ray_walk G vtx e hs ht s j⟩⟩
  let t := a + s + 1
  let idx := fun k : ℤ => (phase hm (-k - t)).val
  let z : ℤ → {d : E // G.src d ∈ D ∧ G.dst d ∈ D} := fun k =>
    ⟨e (s + idx k), by
      rw [hs, ht, Nat.add_assoc]
      exact ⟨mem _ (phase hm (-k - t)).isLt, mem _ (phase hm (-k - t)).isLt.le⟩⟩
  have seam (k : ℤ) : (G.induced D).dst (z k) = (G.induced D).src (z (k+1)) := by
    apply Subtype.ext
    change G.dst (e (s + idx k)) = G.src (e (s + idx (k+1)))
    rw [ht, hs, Nat.add_assoc]
    have next := phase_next hm (-(k+1) - t)
    rw [show -(k+1) - t + 1 = -k - t by omega] at next
    rcases next with h | ⟨h,h'⟩
    · exact congrArg (fun j => vtx (s+j)) h.symm
    · change idx (k+1) + 1 = m at h
      change idx k = 0 at h'
      rw [h,h',cl,Nat.add_zero]
  refine ⟨D,cyc,⟨z,seam⟩,?_,?_⟩
  · funext i
    change label (e (s + idx (-i))) = _
    rw [lab, Nat.cast_add, show a + ((s : ℤ) + idx (-i)) + 1 = t + idx (-i) by unfold t; ring]
    simp only [extendRing, idx, neg_neg, phase_match n hm hd]
  · intro k
    apply Subtype.ext
    change e (s + idx (k+m)) = e (s + idx k)
    have h : idx (k+m) = idx k := by
      unfold idx
      apply Int.ofNat_inj.mp
      rw [phase_cast, phase_cast, show -(k+(m : ℤ)) - t = -k - t - m by omega, Int.sub_emod_right]
    rw [h]

end Rays

variable [Fintype A] (f : Rule A) [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "Mach" => (Iterate.scan f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))

noncomputable def output (D : Set V₁) : Set (Line A) :=
  presented ((Q).induced D) (fun e => (Mach).label e.val)

/-- A unique full-line lift would be periodic and would give a unique ring lift. -/
theorem ambiguous_output (n : Width) (y : RingConfig A n)
    (bad : Fib.size (f.onRing n) ⟨1⟩ y ≠ 1) :
    ∃ x z : Line A, f.onLine x = extendRing n y ∧ f.onLine z = extendRing n y ∧ x ≠ z := by
  obtain ⟨x,hx⟩ := AmbiguityUnion.onto f (extendRing n y)
  by_contra! h
  have unique (z : Line A) (hz : f.onLine z = extendRing n y) : z = x := h z x hz hx
  have per : shift n.val x = x := by
    apply unique
    have comm : f.onLine (shift n.val x) = shift n.val (f.onLine x) := by
      funext i
      unfold Rule.onLine SoficPresentation.shift
      refine congrArg (fun s => f.perm s (x (i + n.val))) ?_
      funext j
      exact congrArg x (by omega)
    rw [comm, hx]
    funext i
    simp only [SoficPresentation.shift, extendRing, phase, Int.add_emod_right]
  let b := Collar.readBlock n.val x 0
  have he : extendRing n b = x := descend_period n x per
  have inj : Function.Injective (extendRing (A := A) n) :=
    Function.LeftInverse.injective (g := fun z => Collar.readBlock n.val z 0) (marked n)
  apply bad
  change (Finset.univ.filter fun z => f.onRing n z = y).card = 1
  apply Finset.card_eq_one.mpr
  refine ⟨b, ?_⟩
  ext z
  rw [Finset.mem_singleton, Finset.mem_filter, and_iff_right (Finset.mem_univ z)]
  constructor
  · intro hz
    apply inj
    rw [he]
    apply unique
    rw [ring_step,hz]
  · rintro rfl
    apply inj
    rw [← ring_step, he, hx]

theorem output_cover (n : Width) (y : RingConfig A n)
    (bad : Fib.size (f.onRing n) ⟨1⟩ y ≠ 1) :
    ∃ D : Set V₁, (Q).cyclic D ∧ extendRing n y ∈ output f D := by
  obtain ⟨x,z,hx,hz,ne⟩ := ambiguous_output f n y bad
  obtain ⟨a,vtx,e,_,ray⟩ := CollisionRay.exists_ray f ⟨1⟩ one_pos x z
    (hx.trans hz.symm) ne
  obtain ⟨i,j,hij,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => vtx (i*n.val))
  obtain ⟨s,t,lt,cl⟩ : ∃ s t : ℕ, s < t ∧ vtx (s*n.val) = vtx (t*n.val) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt lt) n.pos
  have endpt : vtx (s*n.val + (t-s)*n.val) = vtx (s*n.val) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le lt.le, ← cl]
  have lab (i : ℕ) : (Mach).label (e i) = extendRing n y (a + i + 1) :=
    (ray i).2.2.2.1.trans (congrFun hx _)
  obtain ⟨D,c,p,hp,_⟩ := close_ray Q vtx e (fun i => (ray i).2.1)
    (fun i => (ray i).2.2.1) (Mach).label n y a lab (s*n.val) ((t-s)*n.val) pos
    (dvd_mul_left _ _) endpt
  exact ⟨D,c,p,hp⟩

noncomputable def inputShift (D : Set V₁) : Set (Line A) :=
  presented ((Q).induced D) (fun e => InputLabels.input f ⟨1⟩ one_pos e.val)

/-- A colliding input itself is the first track at the original width. -/
theorem input_closed (n : Width) (x : RingConfig A n)
    (multi : 2 ≤ Fib.size (f.onRing n) ⟨1⟩ (f.onRing n x)) :
    ∃ D : Set V₁, (Q).cyclic D ∧
      ∃ p : BiPath ((Q).induced D),
        spatial ((Q).induced D) (fun e => InputLabels.input f ⟨1⟩ one_pos e.val) p =
          extendRing n x ∧ ∀ k : ℤ, p.val (k + n.val) = p.val k := by
  obtain ⟨z,hz,ne⟩ : ∃ z, f.onRing n z = f.onRing n x ∧ x ≠ z := by
    by_contra! h
    have eq : Fib.size (f.onRing n) ⟨1⟩ (f.onRing n x) = 1 := by
      change (Finset.univ.filter fun z => f.onRing n z = f.onRing n x).card = 1
      apply Finset.card_eq_one.mpr
      refine ⟨x, ?_⟩
      ext z
      rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ z)]
      exact ⟨fun he => (h z he).symm, fun he => congrArg (f.onRing n) he⟩
    omega
  have eq : f.onLine (extendRing n x) = f.onLine (extendRing n z) := by
    rw [ring_step, ring_step, hz]
  have neq : extendRing n x ≠ extendRing n z := by
    intro h
    apply ne
    rw [← marked n x, ← marked n z, h]
  obtain ⟨a,vtx,e,_,ray⟩ := CollisionRay.exists_ray f ⟨1⟩ one_pos
    (extendRing n x) (extendRing n z) eq neq
  have per (b : RingConfig A n) :
      CollisionRay.ctx f ⟨1⟩ (extendRing n b) (a + n.val) =
      CollisionRay.ctx f ⟨1⟩ (extendRing n b) (a + (↑(0 : ℕ) : ℤ)) := by
    funext i
    simp only [CollisionRay.ctx, Nat.cast_zero, add_zero, extendRing, phase,
      show a + (n.val : ℤ) + i.val + 1 = a + i.val + 1 + n.val by omega, Int.add_emod_right]
  have cl : vtx (0+n.val) = vtx 0 := by
    apply Subtype.ext
    rw [zero_add, (ray n.val).1, (ray 0).1, per, per]
  exact close_ray Q vtx e (fun i => (ray i).2.1) (fun i => (ray i).2.2.1)
    (InputLabels.input f ⟨1⟩ one_pos) n x a (fun i => (ray i).2.2.2.2.2.1)
    0 n.val n.pos (dvd_refl _) cl

noncomputable def meet (j : ℕ) (D E : Set V₁) : Set (Line A) :=
  (f.lineAt ⟨j⟩ '' output f D) ∩ inputShift f E

theorem transported (n : Width) (j : ℕ) (y : RingConfig A n)
    (bad : y ∈ Fib.bad (f.onRing n) ⟨1⟩)
    (branch : (f.onRing n)^[j] y ∈ Fib.branching (f.onRing n)) :
    ∃ D E : Set V₁, (Q).cyclic D ∧ (Q).cyclic E ∧
      extendRing n ((f.onRing n)^[j] y) ∈ meet f j D E := by
  obtain ⟨D,hd,out⟩ := output_cover f n y (Finset.mem_filter.mp bad).2
  obtain ⟨E,he,p,read,_⟩ := input_closed f n _ (Finset.mem_filter.mp branch).2
  exact ⟨D,E,hd,he,⟨extendRing n y,out,ring_iterate f n y j⟩,p,read⟩

theorem containment (n : Width) (k : ℕ) (x : RingConfig A n)
    (hx : x ∈ Fib.bad (f.onRing n) ⟨k⟩ ∩ Fib.branching (f.onRing n)) :
    ∃ j < k, ∃ D E : Set V₁, (Q).cyclic D ∧ (Q).cyclic E ∧ extendRing n x ∈ meet f j D E := by
  obtain ⟨bad, branch⟩ := Finset.mem_inter.mp hx
  obtain ⟨j,hj,w⟩ := Finset.mem_biUnion.mp (Defect.bad_subset (f.onRing n) k bad)
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp w
  exact ⟨j,Finset.mem_range.mp hj,transported f n j y hy branch⟩

def Avoid (T : ℕ) : Prop :=
  ∀ j : ℕ, j + 2 ≤ T → ∀ D E : Set V₁, Critical Q D → Critical Q E →
    f.lineAt ⟨j⟩ '' output f D ≠ inputShift f E

/-- Attaining the upper scale forces both criticality and equality.
This handles proper intersections and subcritical components together. -/
theorem drop (T : ℕ) (pos : 0 < rho Q) (avoid : Avoid f T)
    (j : ℕ) (hj : j+2 ≤ T) (D E : Set V₁) (hd : (Q).cyclic D) (he : (Q).cyclic E)
    (ne : (meet f j D E).Nonempty) :
    entropy (meet f j D E) < Real.log (rho Q) := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let Y := f.lineAt ⟨j⟩ '' output f D
  let U := inputShift f E
  let X := meet f j D E
  have sy : IrreducibleSofic.{u,u,u} Y := LabelsClosure.recoded_sofic f D hd j
  have su : IrreducibleSofic.{u,u,u} U := (LabelsClosure.base f E he).1
  have closed : IsClosed X := sy.closed.inter su.closed
  have inv (d : ℤ) : shift d '' X = X := by
    have inj : Function.Injective (shift (A := A) d) := by
      intro a b h
      funext i
      simpa [SoficPresentation.shift] using congrFun h (i-d)
    change shift d '' (Y ∩ U) = Y ∩ U
    rw [Set.image_inter inj, sy.invariant, su.invariant]
  by_contra! big
  have force (S : Set V₁) (Z : Set (Line A)) (hS : (Q).cyclic S)
      (inc : X ⊆ Z) (minimal : EntropyMinimalAt Z (rho ((Q).induced S)))
      (lo : 1 ≤ rho ((Q).induced S)) : Critical Q S ∧ X = Z := by
    have upper := inside_le hS.1
    rw [inside_induced] at upper
    have lp := zero_lt_one.trans_le lo
    have hs : entropy Z ≤ entropy X := by
      rw [minimal.1]
      exact (Real.log_le_log lp upper).trans big
    have eq := minimal.rigid ne closed inv inc hs
    have bound : Real.log (rho Q) ≤ Real.log (rho ((Q).induced S)) :=
      big.trans_eq ((congrArg entropy eq).trans minimal.1)
    exact ⟨⟨hS.1, pos, (inside_induced Q S).trans
      (le_antisymm upper ((Real.log_le_log_iff pos lp).mp bound))⟩, eq⟩
  obtain ⟨cd,ey⟩ := force D Y hd Set.inter_subset_left
    (LabelsClosure.windows f D hd j).2.2.2.2 (LabelsClosure.base f D hd).2.2.2.2.2.1
  obtain ⟨ce,eu⟩ := force E U he Set.inter_subset_right
    (LabelsClosure.base f E he).2.2.2.2.2.2.1 (LabelsClosure.base f E he).2.2.2.2.2.1
  exact avoid j hj D E cd ce (ey.symm.trans eu)

omit [DecidableEq A] in
theorem word_rate (X : Set (Line A)) {r : ℝ} (hr : 0 < r)
    (gap : X.Nonempty → entropy X < Real.log r) :
    ∃ b : ℝ, 0 < b ∧ b < r ∧
      (fun n => (RecodedEntropy.count X n : ℝ)) =O[atTop] (fun n : ℕ => b ^ n) := by
  by_cases ne : X.Nonempty
  · obtain ⟨a,ha,hb⟩ := exists_between (gap ne)
    refine ⟨Real.exp a, Real.exp_pos _, (Real.exp_lt_exp.mpr hb).trans_eq (Real.exp_log hr),
      IsBigO.of_bound 1 ?_⟩
    filter_upwards [(ProperEntropy.rate_limit ne).eventually (gt_mem_nhds ha),
      eventually_gt_atTop (0 : ℕ)] with n h hn
    have hpos : 0 < (RecodedEntropy.count X n : ℝ) := by
      rw [ProperEntropy.count_eq]
      exact Nat.cast_pos.mpr (BlockEntropyLimit.count_pos X ne n)
    have hlog := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mp
      (show Real.log (RecodedEntropy.count X n : ℝ) / n < a from h)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos,
      abs_of_pos (pow_pos (Real.exp_pos a) n), one_mul, ← Real.exp_nat_mul, mul_comm (n : ℝ)]
    exact ((Real.log_lt_iff_lt_exp hpos).mp hlog).le
  · obtain ⟨b,hb,lt⟩ := exists_between hr
    refine ⟨b,hb,lt,IsBigO.of_bound 0 ?_⟩
    filter_upwards with n
    have emp : Collar.language n X = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨y,hy,_⟩
      exact ne ⟨y,hy⟩
    simp [RecodedEntropy.count, emp]

noncomputable def indices (T : ℕ) : Finset (Fin T × Set V₁ × Set V₁) :=
  Finset.univ.filter fun i => i.1.val + 2 ≤ T ∧ (Q).cyclic i.2.1 ∧ (Q).cyclic i.2.2

/-- The restriction at zero returns the original marked ring configuration.
Every copy in the union is counted at the original width. -/
theorem indexed_bound (T : ℕ) (n : Width) {k : ℕ} (lt : k < T) :
    Fib.exceptions (f.onRing n) ⟨k⟩ ≤
      ∑ i ∈ indices f T, RecodedEntropy.count (meet f i.1.val i.2.1 i.2.2) n.val := by
  let words := fun i : Fin T × Set V₁ × Set V₁ =>
    Finset.univ.filter fun w : Fin n.val → A =>
      w ∈ Collar.language n.val (meet f i.1.val i.2.1 i.2.2)
  have cover : Fib.bad (f.onRing n) ⟨k⟩ ∩ Fib.branching (f.onRing n) ⊆
      (indices f T).biUnion words := by
    intro x hx
    obtain ⟨j,hj,D,E,hd,he,mem⟩ := containment f n k x hx
    refine Finset.mem_biUnion.mpr ⟨(⟨j,hj.trans lt⟩,D,E), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change j+2 ≤ T; omega,hd,he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendRing n x, mem, 0, marked n x⟩
  refine (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro i _
  unfold RecodedEntropy.count
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem exception_rate (T : ℕ) (pos : 0 < rho Q) (avoid : Avoid f T) :
    ∃ b : ℝ, 0 < b ∧ b < rho Q ∧ ∀ k : ℕ, 1 ≤ k → k < T →
      (fun n => (Fib.exceptions (ringFamily f n) ⟨k⟩ : ℝ)) =O[atTop] (fun n : ℕ => b ^ n) := by
  obtain ⟨b,K,N,bp,lt,_,all⟩ := BinTransfer.uniform_rates (indices f T)
    (fun i n => (RecodedEntropy.count (meet f i.1.val i.2.1 i.2.2) n : ℝ)) (rho Q) pos (by
      intro i hi
      obtain ⟨hj,hd,he⟩ := (Finset.mem_filter.mp hi).2
      exact word_rate _ pos (drop f T pos avoid _ hj _ _ hd he))
  refine ⟨b,bp,lt,?_⟩
  intro k _ hk
  apply IsBigO.of_bound ((indices f T).card * K)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with n hN hn
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_pos (pow_pos bp _), mul_assoc]
  let w : Width := ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  have h := (Nat.cast_le (α := ℝ)).mpr (indexed_bound f T w hk)
  refine h.trans ?_
  rw [Nat.cast_sum, show w.val = n from max_eq_left hn]
  calc
    _ ≤ ∑ _i ∈ indices f T, K * b ^ n :=
      Finset.sum_le_sum fun i hi => (le_abs_self _).trans (all i hi n hN)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem bins (T : ℕ) (hT : 1 ≤ T) (pos : 0 < rho Q) (avoid : Avoid f T) :
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < rho Q ∧ 0 ≤ K ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∀ n ≥ N,
        |BinTransfer.binError (ringFamily f) r a n| ≤ K * θ ^ n := by
  obtain ⟨b,bp,lt,rate⟩ := exception_rate f T pos avoid
  apply (JointTransfer.uniform_iff (ringFamily f) (M := f.capacity)
    (fun n => RingBoundary.hasCap f ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩)
    hT pos).mp
  exact fun k hk kt => ⟨b,bp,lt,rate k hk kt⟩

end P2A.AvoidanceUpper
