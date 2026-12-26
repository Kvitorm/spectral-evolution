import P2A.SynchronousLabels
import P2A.LabelsClosure
import P2A.RingTrace
import P2A.JointTransfer

open P2A.Core P2A.Walks P2A.LabelCounts P2A.TwoSidedLabels
open P2A.SynchronousLabels P2A.CriticalLift P2A.PeriodSupport
open Filter
open scoped Classical Topology Matrix Matrix.Norms.Operator

/-! A critical return produces a signed defect on all sufficiently large
multiples of one period. All decoding retains the marked width. -/
namespace P2A.RingReturnLower
noncomputable section
attribute [local instance] P2A.Walks.walkEnum
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
universe u v w
variable {A : Type u} {V : Type v} {F : Type w}

section Product
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))
variable (D E : Set (Pair (f.Boundary ⟨1⟩))) (j : ℕ)
local notation "H" => (Graph.induced Q D)
local notation "I₁" => (Graph.induced Q E)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "S" => (sync W I₁ L ins)
local notation "B₁" => (Fintype.card D * Fintype.card A ^ (j * f.span))
local notation "B₂" => (Fintype.card E)
local notation "J₁" => (closedWords W L)
local notation "J₂" => (closedWords I₁ ins)

def Returns : Prop :=
  Critical Q D ∧ Critical Q E ∧
    f.lineAt ⟨j⟩ '' presented H outs = presented I₁ ins

theorem matching (h : Returns f D E j) :
    presented W L = presented I₁ ins ∧
    presented S (common L ins) = presented I₁ ins := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  have eq := (LabelsClosure.windows f D (critical_cyclic h.1) j).2.1.trans h.2.2
  exact ⟨eq, (intersection W I₁ L ins).trans (by rw [eq, Set.inter_self])⟩

end Product

section Trace
variable [Fintype V] [Fintype F] [DecidableEq V] (G : Graph V F)

theorem diagonal_le (x : V) (n : ℕ) :
    (G.adj ^ n) x x ≤ Matrix.trace (G.adj ^ n) :=
  Finset.single_le_sum (f := fun y => (G.adj ^ n) y y) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ x)

/-- If every component were subcritical then even the normalized sum of
the diagonal entries would tend to zero. -/
theorem critical_exists (pos : 0 < rho G) : ∃ C, Critical G C := by
  by_contra none
  have decay (x : V) :
      Tendsto (fun n : ℕ => ((G.adj ^ n) x x : ℝ) / rho G ^ n) atTop (𝓝 0) := by
    let C := G.component x
    let R := G.induced C
    have sc : G.isSCC C := ⟨x,rfl⟩
    let a : C := ⟨x,LiftReach.self_reach G x,LiftReach.self_reach G x⟩
    have lt : rho R < rho G := by
      rw [show rho R = inside G C from (inside_induced G C).symm]
      exact lt_of_le_of_ne (inside_le sc) (fun eq => none ⟨C,sc,pos,eq⟩)
    let b := ((Nat.castRingHom ℂ).mapMatrix R.adj).charpoly.roots.card
    have lim : Tendsto (fun n : ℕ => (b : ℝ) * (rho R / rho G)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (show 0 ≤ rho R from ENNReal.toReal_nonneg) pos.le)
        ((div_lt_one pos).mpr lt)).const_mul (b : ℝ)
    refine squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (pow_pos pos n).le)
      (fun n => ?_) lim
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_pos pos _).le
    have z := diagonal_le (G.induced C) a n
    rw [InternalWalks.scc_pow G sc] at z
    exact (Nat.cast_le.mpr z).trans ((TraceGrowth.trace_bounds R.adj).1 n)
  have lim : Tendsto (fun n : ℕ => ((G.adj ^ n).trace : ℝ) / rho G ^ n) atTop (𝓝 0) := by
    simpa only [Matrix.trace, Matrix.diag_apply, Nat.cast_sum, Finset.sum_div, Finset.sum_const_zero]
      using tendsto_finset_sum Finset.univ (fun x _ => decay x)
  obtain ⟨c,hc,hf⟩ := (TraceGrowth.trace_bounds G.adj).2
  obtain ⟨n,lower,upper⟩ := (hf.and_eventually (lim.eventually (gt_mem_nhds hc))).exists
  exact (not_lt_of_ge lower) ((div_lt_iff₀ (pow_pos pos n)).mp upper)

variable {C : Set V}
local notation "R₁" => (Graph.induced G C)

/-- A row attaining the maximum Perron coordinate supplies mass at every length. -/
theorem heavy_row (h : Critical G C) :
    ∃ x : C, ∀ n : ℕ, rho G ^ n ≤ ∑ y : C, (((R₁).adj ^ n) x y : ℝ) := by
  obtain ⟨_,_,v,hv,eq⟩ := ComponentPerron.component_perron G (critical_cyclic h)
  change _ = rho R₁ • v at eq
  rw [← inside_induced G C, h.2.2] at eq
  letI : Nonempty C := (LiftReach.scc_nonempty h.1).to_subtype
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let B := (Nat.castRingHom ℝ).mapMatrix (R₁).adj
  have eigen (n : ℕ) : (B ^ n) *ᵥ v = rho G ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, show B *ᵥ v = rho G • v from eq,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  refine ⟨x, fun n => ?_⟩
  apply le_of_mul_le_mul_right _ (hv x)
  rw [Finset.sum_mul]
  change (rho G ^ n • v) x ≤ _
  rw [← eigen]
  simp only [B, Matrix.mulVec, dotProduct, Positive.power_entry]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hx y (Finset.mem_univ y)) (Nat.cast_nonneg _)

/-- A single positive padding length works for every reachable endpoint
at every length divisible by the component period. -/
theorem fixed_pad (hc : G.cyclic C) (x : C) :
    ∃ L : ℕ, period G C ∣ L ∧ ∀ k : ℕ, period G C ∣ k → ∀ y : C,
      0 < ((R₁).adj ^ k) x y → 0 < ((R₁).adj ^ L) y x := by
  have back (y : C) : ∃ r : ℕ, Nonempty (G.Walk y.val x.val r) :=
    same_scc G hc.1 y.property x.property
  choose r hr using back
  obtain ⟨N,sat⟩ := vertex_saturation G x.val
  let L := (N + Finset.univ.sup r + 1) * period G C
  have big : N + Finset.univ.sup r + 1 ≤ L := Nat.le_mul_of_pos_right _ (period_pos G hc)
  have d : period G C ∣ L := dvd_mul_left _ _
  refine ⟨L,d,?_⟩
  intro k dk y h
  rw [InternalWalks.scc_pow G hc.1, InternalWalks.pow_pos_iff] at h ⊢
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := hr y
  have dr : period G C ∣ r y := by
    apply (Nat.dvd_add_right dk).mp
    rw [period_eq G hc.1 x.property]
    exact vertexPeriod_dvd G (PeriodSupport.append G p q)
  have small := Finset.le_sup (f := r) (Finset.mem_univ y)
  have dvd : vertexPeriod G x.val ∣ L - r y := by
    rw [← period_eq G hc.1 x.property]
    exact Nat.dvd_sub d dr
  obtain ⟨loop⟩ := ((sat (L-r y) (by omega)).mpr dvd).2
  have full : Nonempty (G.Walk y.val x.val (r y + (L-r y))) :=
    ⟨PeriodSupport.append G q loop⟩
  rwa [Nat.add_sub_of_le (by omega : r y ≤ L)] at full

theorem component_lower (h : Critical G C) :
    ∃ c : ℝ, ∃ N : ℕ, 0 < c ∧ ∀ n : ℕ, N ≤ n → period G C ∣ n →
      c * rho G ^ n ≤ ((G.adj ^ n).trace : ℝ) := by
  obtain ⟨x,row⟩ := heavy_row G h
  obtain ⟨L,d,pad⟩ := fixed_pad G (critical_cyclic h) x
  have pos := h.2.1
  refine ⟨(rho G ^ L)⁻¹,L,inv_pos.mpr (pow_pos pos L),?_⟩
  intro n hn dn
  let k := n - L
  have dk : period G C ∣ k := Nat.dvd_sub dn d
  have sum : L + k = n := Nat.add_sub_of_le hn
  have scale : (rho G ^ L)⁻¹ * rho G ^ n = rho G ^ k := by
    conv => lhs; rhs; rw [← sum, pow_add]
    exact inv_mul_cancel_left₀ (pow_pos pos L).ne' _
  rw [scale]
  refine (row k).trans ?_
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine le_trans ?_ (diagonal_le G x.val n)
  rw [← InternalWalks.scc_pow G h.1 n x x, show n = k + L by omega, pow_add, Matrix.mul_apply]
  apply Finset.sum_le_sum
  intro y _
  by_cases hp : 0 < ((R₁).adj ^ k) x y
  · exact Nat.le_mul_of_pos_right _ (pad k dk y hp)
  · rw [Nat.eq_zero_of_not_pos hp, zero_mul]

theorem trace_lower (pos : 0 < rho G) :
    ∃ c : ℝ, ∃ p N : ℕ, 0 < c ∧ 0 < p ∧ ∀ n : ℕ, N ≤ n → p ∣ n →
      c * rho G ^ n ≤ ((G.adj ^ n).trace : ℝ) := by
  obtain ⟨C,h⟩ := critical_exists G pos
  obtain ⟨c,N,hc,low⟩ := component_lower G h
  exact ⟨c,period G C,N,hc,period_pos G (critical_cyclic h),low⟩

end Trace

section Languages
variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq A] (G : Graph V F) (l : F → A)

/-- Extend paths in a graph whose entire vertex set is cyclic. -/
theorem full_blocks (h : G.cyclic Set.univ) (n : ℕ) :
    blocks G l n = ↑((language G l n).image reverseWord) := by
  ext a
  change _ ↔ a ∈ (language G l n).image reverseWord
  rw [Finset.mem_image]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,s,rfl⟩
    obtain ⟨x,y,q,hq⟩ := window (A := A) G p s n
    exact ⟨read G l q,(mem_language G l _).mpr ⟨⟨x,y,q⟩,rfl⟩,(hq l).symm⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨⟨x,y,q⟩,rfl⟩ := (mem_language G l b).mp hb
    obtain ⟨sc,z,hz,k,⟨loop⟩⟩ := h
    obtain ⟨i,⟨u⟩⟩ := same_scc G sc (Set.mem_univ y) hz
    obtain ⟨j,⟨v⟩⟩ := same_scc G sc hz (Set.mem_univ x)
    let r := PeriodSupport.append G (PeriodSupport.append G u loop) v
    obtain ⟨c,_,hc⟩ := close_prefix G q r (by omega)
    let p := periodic G c (by omega)
    refine ⟨spatial G l p,⟨p,rfl⟩,1-n,?_⟩
    funext t
    change l (p.val (-(1 - (n : ℤ) + t.val))) = read G l q t.rev
    have tlt : t.val < n := t.isLt
    have ht : t.rev.val = n - (t.val+1) := rfl
    rw [show -(1 - (n : ℤ) + t.val) = (t.rev.val : ℤ) by omega, read_names]
    change l (read G id c (phase (show 0 < i + (k+1) + j + n by omega) (t.rev.val : ℤ))) = _
    rw [phase_nat _ t.rev.val (lt_of_lt_of_le (show t.rev.val < n from t.rev.isLt)
      (Nat.le_add_left n (i+(k+1)+j)))]
    exact congrArg l (hc t.rev)

end Languages

section Estimates
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))
variable (D E : Set (Pair (f.Boundary ⟨1⟩))) (j : ℕ)
local notation "H" => (Graph.induced Q D)
local notation "I₁" => (Graph.induced Q E)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "S" => (sync W I₁ L ins)
local notation "B₁" => (Fintype.card D * Fintype.card A ^ (j * f.span))
local notation "B₂" => (Fintype.card E)
local notation "J₁" => (closedWords W L)
local notation "J₂" => (closedWords I₁ ins)

theorem data_of_return (h : Returns f D E j) :
    0 < B₁ ∧ 0 < B₂ ∧ BoundedBy W L B₁ ∧ BoundedBy I₁ ins B₂ ∧
    BoundedBy S (common L ins) (B₁ * B₂) ∧ rho S = rho Q ∧ 0 < rho S := by
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨cyc,_,bl,rad,_⟩ := LabelsClosure.windows f D (critical_cyclic h.1) j
  have br := (LabelsClosure.base f E (critical_cyclic h.2.1)).2.2.2.1
  have bp : 0 < B₁ := Nat.mul_pos
    (Fintype.card_pos_iff.mpr (LiftReach.scc_nonempty h.1.1).to_subtype)
    (pow_pos (by have := f.alphabet; omega) _)
  have cp : 0 < B₂ := Fintype.card_pos_iff.mpr (LiftReach.scc_nonempty h.2.1.1).to_subtype
  have eq : rho S = rho Q := by
    refine (finite_radius W I₁ L ins bp cp bl br ?_).trans
      (rad.trans ((inside_induced Q D).symm.trans h.1.2.2))
    intro n
    apply Finset.image_injective (reverseWord_involutive (A := A) (k := ⟨n⟩)).injective
    apply Finset.coe_injective
    rw [← full_blocks W L cyc n, ← blocks_eq Q (critical_cyclic h.2.1) ins n]
    simp only [blocks, (matching f D E j h).1]
  exact ⟨bp,cp,bl,br,product_bound W I₁ L ins bl br,eq,h.1.2.1.trans_eq eq.symm⟩

theorem product_trace (h : Returns f D E j) :
    ∃ c : ℝ, ∃ p N : ℕ, 0 < c ∧ 0 < p ∧ ∀ n : ℕ, N ≤ n → p ∣ n →
      c * rho Q ^ n ≤ (((S).adj ^ n).trace : ℝ) := by
  obtain ⟨_,_,_,_,_,eq,pos⟩ := data_of_return f D E j h
  rw [← eq]
  exact trace_lower S pos

end Estimates

section Decoding
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))
variable (D E : Set (Pair (f.Boundary ⟨1⟩))) (j : ℕ)
local notation "H" => (Graph.induced Q D)
local notation "I₁" => (Graph.induced Q E)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "S" => (sync W I₁ L ins)
local notation "B₁" => (Fintype.card D * Fintype.card A ^ (j * f.span))
local notation "B₂" => (Fintype.card E)
local notation "J₁" => (closedWords W L)
local notation "J₂" => (closedWords I₁ ins)

theorem common_count (h : Returns f D E j) :
    ∃ c : ℝ, ∃ p N : ℕ, 0 < c ∧ 0 < p ∧ ∀ n : ℕ, N ≤ n → p ∣ n →
      c * rho Q ^ n ≤ ((J₁ n ∩ J₂ n).card : ℝ) := by
  obtain ⟨bp,cp,bl,br,_⟩ := data_of_return f D E j h
  obtain ⟨c,p,N,hc,hp,low⟩ := product_trace f D E j h
  obtain ⟨pos,bound⟩ := large_multiples W I₁ L ins bp cp bl br hc hp low
  exact ⟨_,p,N,pos,hp,bound⟩

end Decoding

/-- Sampling starts at 1−n so that scan edge zero reads site n−1. -/
def sample (n : Width) (x : Line A) : RingConfig A n :=
  fun i => x (1 - (n.val : ℤ) + i.val)

theorem closed_path [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq A]
    (G : Graph V F) (l : F → A) (n : Width) (a : RingConfig A n)
    (ha : a ∈ closedWords G l n.val) :
    ∃ p : BiPath G, (∀ k : ℤ, p.val (k+n.val) = p.val k) ∧
      sample n (spatial G l p) = a := by
  obtain ⟨x,q,rfl⟩ := (mem_closed G l a).mp ha
  refine ⟨periodic G q n.pos,periodic_add G q n.pos,?_⟩
  funext i
  have hi := i.isLt
  have hr : i.rev.val = n.val - (i.val+1) := rfl
  change l (read G id q (phase n.pos (-(1 - (n.val : ℤ) + i.val)))) = read G l q i.rev
  rw [show -(1 - (n.val : ℤ) + i.val) = (i.rev.val : ℤ) by omega,
    phase_nat n.pos i.rev.val i.rev.isLt, read_names G l q]

section Rings
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))
variable (D E : Set (Pair (f.Boundary ⟨1⟩))) (j : ℕ)
local notation "H" => (Graph.induced Q D)
local notation "I₁" => (Graph.induced Q E)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "S" => (sync W I₁ L ins)
local notation "B₁" => (Fintype.card D * Fintype.card A ^ (j * f.span))
local notation "B₂" => (Fintype.card E)
local notation "J₁" => (closedWords W L)
local notation "J₂" => (closedWords I₁ ins)

omit [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A] in
theorem ring_sampling (n : Width) (x : Line A)
    (per : ∀ i : ℤ, x (i+n.val) = x i) :
    sample n (f.lineAt ⟨j⟩ x) = (f.onRing n)^[j] (sample n x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have next (i : ℤ) : f.onLine x (i+n.val) = f.onLine x i := by
      unfold Rule.onLine
      rw [per]
      refine congrArg (fun s => f.perm s (x i)) ?_
      funext a
      rw [show i + (n.val : ℤ) + a.val + 1 = i + a.val + 1 + n.val by omega, per]
    have reps (i : ℤ) (m : ℕ) : x (i + (n.val : ℤ) * m) = x i := by
      induction m with
      | zero => simp
      | succ m h => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, per, h]
    have one : sample n (f.onLine x) = f.onRing n (sample n x) := by
      funext i
      unfold sample Rule.onLine Rule.onRing
      refine congrArg (fun s => f.perm s (x (1 - (n.val : ℤ) + i.val))) ?_
      funext a
      let m := i.val + a.val + 1
      have split : (↑(m % n.val) : ℤ) + (n.val : ℤ) * ↑(m / n.val) = m := by
        exact_mod_cast Nat.mod_add_div m n.val
      have red := reps (1 - (n.val : ℤ) + ↑(m % n.val)) (m / n.val)
      rw [add_assoc, split] at red
      simpa only [m,Nat.cast_add,Nat.cast_one,add_assoc] using red
    change sample n (f.onLine^[j+1] x) = _
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← one]
    exact ih _ next

omit [DecidableEq A] in
theorem periodic_collision (n : Width) (p : BiPath H)
    (per : ∀ k : ℤ, p.val (k+n.val) = p.val k) :
    ∃ z : RingConfig A n, sample n (spatial H ins p) ≠ z ∧
      f.onRing n (sample n (spatial H ins p)) = sample n (spatial H outs p) ∧
      f.onRing n z = sample n (spatial H outs p) := by
  let y := sample n (spatial H outs p)
  let v := fun k : ℤ => (Q).src (p.val k).val
  let s := (v 0).val
  let b := RingBoundary.suffix f ⟨1⟩ one_pos n y
  have step (k : ℤ) : (Q).dst (p.val k).val = v (k+1) :=
    congrArg Subtype.val (p.property k)
  have eq (i : ℕ) (hi : i ≤ n.val) :
      (b s.1 i, b s.2 i) = (v ((n.val : ℤ) - i)).val := by
    refine Nat.decreasingInduction (n := n.val)
      (motive := fun k _ => (b s.1 k,b s.2 k) = (v ((n.val : ℤ) - k)).val) ?_ ?_ hi
    · intro k hk ih
      let t := (n.val : ℤ) - ↑(k+1 : ℕ)
      have readout : y ⟨k,hk⟩ = (p.val t).val.val.2 := by
        change (p.val (-(1 - (n.val : ℤ) + ↑k))).val.val.2 = _
        rw [show -(1 - (n.val : ℤ) + ↑k) = t by unfold t; omega]
      have a := congrArg Prod.fst ih
      have b' := congrArg Prod.snd ih
      change b s.1 (k+1) = (v t).val.1 at a
      change b s.2 (k+1) = (v t).val.2 at b'
      rw [show (n.val : ℤ) - k = t + 1 by unfold t; omega, ← step]
      unfold b at *
      rw [RingBoundary.suffix_step f _ _ n y _ k hk, RingBoundary.suffix_step f _ _ n y _ k hk,
        a,b',readout]
      rfl
    · simp only [b,RingBoundary.suffix_end, sub_self,s]
  have ends := eq 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,sub_zero,b,RingBoundary.suffix_zero] at ends
  have turn : v n.val = v 0 := by
    unfold v
    rw [show p.val n.val = p.val 0 by simpa using per 0]
  rw [turn] at ends
  let l : RingBoundary.Fixed f ⟨1⟩ one_pos n y := ⟨s.1,congrArg Prod.fst ends⟩
  let r : RingBoundary.Fixed f ⟨1⟩ one_pos n y := ⟨s.2,congrArg Prod.snd ends⟩
  let dec := RingBoundary.decode f ⟨1⟩ one_pos n y
  have first : sample n (spatial H ins p) = dec l.val := by
    funext i
    let k := -(1 - (n.val : ℤ) + i.val)
    change InputLabels.input f ⟨1⟩ one_pos (p.val k).val =
      b s.1 i.val ⟨0,Nat.mul_pos f.positive one_pos⟩
    have hs : b s.1 i.val = (v ((n.val : ℤ) - i.val)).val.1 := congrArg Prod.fst (eq i.val i.isLt.le)
    rw [hs, show (n.val : ℤ) - i.val = k+1 by unfold k; omega, ← step, InputLabels.head_eq]
  rw [first]
  refine ⟨dec r.val,?_,RingBoundary.decode_output f _ _ n y l,RingBoundary.decode_output f _ _ n y r⟩
  intro same
  exact (v 0).property ((RingBoundary.cut_decode f _ _ n y l).symm.trans
    ((congrArg (fun z => RingBoundary.cut f ⟨1⟩ n z 0) same).trans
      (RingBoundary.cut_decode f _ _ n y r)))

omit [DecidableEq (f.Boundary ⟨1⟩)] in
theorem two_fiber (n : Width) (k : ℕ) (x z y : RingConfig A n)
    (ne : x ≠ z) (hx : (f.onRing n)^[k] x = y) (hz : (f.onRing n)^[k] z = y) :
    2 ≤ Fib.size (f.onRing n) ⟨k⟩ y := by
  apply Finset.one_lt_card.mpr
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,
    z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,ne⟩

/-- Align the window path by shifting scan time forward before projecting.
A coordinate projection of an n-periodic path still has period n. -/
theorem recoded_collision (n : Width) (a : RingConfig A n) (ha : a ∈ J₁ n.val) :
    ∃ y : RingConfig A n, (f.onRing n)^[j] y = a ∧ 2 ≤ Fib.size (f.onRing n) ⟨1⟩ y := by
  obtain ⟨q,per,rfl⟩ := closed_path W L n a ha
  let d := j * f.span
  let p := WindowGraph.project H d (WindowGraph.shift W (d : ℤ) q)
  have ep (k : ℤ) : p.val (k+n.val) = p.val k := by
    change WindowGraph.first H (q.val (k+n.val+d)) = WindowGraph.first H (q.val (k+d))
    rw [add_right_comm,per]
  have aligned : f.lineAt ⟨j⟩ (spatial H outs p) = spatial W L q := by
    rw [← RecodedPresentation.aligned H outs f j p]
    unfold p
    rw [WindowGraph.slide_project]
    apply congrArg (spatial W L)
    apply Subtype.ext
    funext s
    change q.val (s + -(d : ℤ) + d) = q.val s
    rw [show s + -(d : ℤ) + d = s by omega]
  have periodic_out (i : ℤ) : spatial H outs p (i+n.val) = spatial H outs p i := by
    have back : p.val (-(i+n.val)) = p.val (-i) := by
      simpa only [show -(i+(n.val : ℤ)) + n.val = -i by omega] using (ep (-(i+n.val))).symm
    unfold spatial
    rw [back]
  obtain ⟨z,ne,hx,hz⟩ := periodic_collision f D n p ep
  refine ⟨sample n (spatial H outs p),?_,two_fiber f n 1 _ z _ ne hx hz⟩
  rw [← ring_sampling f j n _ periodic_out, aligned]

theorem depth_lower (n : Width) (a : RingConfig A n) (ha : a ∈ J₁ n.val) :
    2 ≤ Fib.size (f.onRing n) ⟨j+1⟩ a := by
  obtain ⟨y,eq,h⟩ := recoded_collision f D j n a ha
  obtain ⟨x,hx,z,hz,ne⟩ := Finset.one_lt_card.mp h
  have first : f.onRing n x = y := (Finset.mem_filter.mp hx).2
  have second : f.onRing n z = y := (Finset.mem_filter.mp hz).2
  exact two_fiber f n (j+1) x z a ne
    (by rw [Function.iterate_succ_apply,first,eq])
    (by rw [Function.iterate_succ_apply,second,eq])

end Rings

section Exceptions
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))
variable (D E : Set (Pair (f.Boundary ⟨1⟩))) (j : ℕ)
local notation "H" => (Graph.induced Q D)
local notation "I₁" => (Graph.induced Q E)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "S" => (sync W I₁ L ins)
local notation "B₁" => (Fintype.card D * Fintype.card A ^ (j * f.span))
local notation "B₂" => (Fintype.card E)
local notation "J₁" => (closedWords W L)
local notation "J₂" => (closedWords I₁ ins)

theorem input_branch (n : Width) (a : RingConfig A n) (ha : a ∈ J₂ n.val) :
    a ∈ Fib.branching (f.onRing n) := by
  obtain ⟨p,per,rfl⟩ := closed_path I₁ ins n a ha
  obtain ⟨z,ne,hx,hz⟩ := periodic_collision f E n p per
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    two_fiber f n 1 _ z _ ne rfl (hz.trans hx.symm)⟩

theorem exceptional (n : Width) :
    J₁ n.val ∩ J₂ n.val ⊆ Fib.bad (f.onRing n) ⟨j+1⟩ ∩ Fib.branching (f.onRing n) := by
  intro a ha
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp ha
  have lower := depth_lower f D j n a h₁
  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,
    input_branch f E n a h₂⟩

/-- Identity inclusion of marked words. No cyclic quotient or loss in width. -/
theorem indexed_count (n : Width) :
    (J₁ n.val ∩ J₂ n.val).card ≤ Fib.exceptions (f.onRing n) ⟨j+1⟩ :=
  Finset.card_le_card (exceptional f D E j n)

theorem exception_lower (h : Returns f D E j) :
    ∃ c : ℝ, ∃ p N : ℕ, 0 < c ∧ 0 < p ∧ ∀ n : Width, N ≤ n.val → p ∣ n.val →
      c * rho Q ^ n.val ≤ (Fib.exceptions (f.onRing n) ⟨j+1⟩ : ℝ) := by
  obtain ⟨c,p,N,hc,hp,low⟩ := common_count f D E j h
  exact ⟨c,p,N,hc,hp,fun n hn dn =>
    (low n.val hn dn).trans (Nat.cast_le.mpr (indexed_count f D E j n))⟩

end Exceptions

section Error
variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "V₁" => (Pair (f.Boundary ⟨1⟩))
variable (D E : Set (Pair (f.Boundary ⟨1⟩))) (j : ℕ)
local notation "H" => (Graph.induced Q D)
local notation "I₁" => (Graph.induced Q E)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "W" => (WindowGraph.graph H (j * f.span))
local notation "L" => (RecodedPresentation.label H outs f j)
local notation "S" => (sync W I₁ L ins)
local notation "B₁" => (Fintype.card D * Fintype.card A ^ (j * f.span))
local notation "B₂" => (Fintype.card E)
local notation "J₁" => (closedWords W L)
local notation "J₂" => (closedWords I₁ ins)

omit [DecidableEq (f.Boundary ⟨1⟩)] in
theorem single_level (T : ℕ) (ht : j+2 ≤ T) (n : Width) :
    (f.capacity : ℝ)⁻¹ * (Fib.exceptions (f.onRing n) ⟨j+1⟩ : ℝ) ≤
      Fib.J (f.onRing n) f.capacity ⟨T⟩ - T * Fib.J (f.onRing n) f.capacity ⟨1⟩ := by
  let g := fun _ : ℕ => f.onRing n
  have b := JointTransfer.joint_bounds g (fun _ => RingBoundary.hasCap f n)
    (show 1 ≤ T by omega) 0
  refine le_trans (mul_le_mul_of_nonneg_left ?_ b.1.le) b.2.2.1
  exact Finset.single_le_sum (f := fun k => (Fib.exceptions (f.onRing n) ⟨k⟩ : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

theorem return_lower (h : Returns f D E j) (T : ℕ) (ht : j+2 ≤ T) :
    ∃ c : ℝ, ∃ p N : ℕ, 0 < c ∧ 0 < p ∧ ∀ n : Width, N ≤ n.val → p ∣ n.val →
      c * rho Q ^ n.val ≤ Fib.J (f.onRing n) f.capacity ⟨T⟩ -
        T * Fib.J (f.onRing n) f.capacity ⟨1⟩ := by
  obtain ⟨c,p,N,hc,hp,low⟩ := exception_lower f D E j h
  have pos : 0 < (f.capacity : ℝ)⁻¹ := by
    apply inv_pos.mpr
    apply Nat.cast_pos.mpr
    unfold Rule.capacity
    exact pow_pos (by have := f.alphabet; omega) _
  refine ⟨(f.capacity : ℝ)⁻¹ * c,p,N,mul_pos pos hc,hp,?_⟩
  intro n hn dn
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (low n hn dn) pos.le).trans (single_level f j T ht n)

end Error

end
end P2A.RingReturnLower
