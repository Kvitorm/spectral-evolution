import P2A.UniformPeriods
import P2A.ComponentPerron

/-! Period phases of critical components and the all-width collision criterion. -/
noncomputable section
namespace P2A.PeripheralBlocks
open P2A.Core P2A.PeriodSupport P2A.CriticalLift Matrix
open P2A.CriticalSequence (R)
open P2A.RingTrace (collisionSeq)
open Filter Asymptotics
open scoped Classical Matrix.Norms.Operator P2A.TopTransport

/-- At period zero we use the empty set. At positive period the equation
x^d = r^d cuts out the scaled roots of unity, with duplicates removed. -/
def Z (r : ℝ) (d : ℕ) : Finset ℂ :=
  if d = 0 then ∅ else
    (Polynomial.X ^ d - Polynomial.C ((r : ℂ)^d)).roots.toFinset

theorem size {r : ℝ} (hr : 0 < r) (d : ℕ) : (Z r d).card = d := by
  by_cases h : d = 0
  · simp [Z,h]
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h
  have hp := pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr.ne')
  have sep : (Polynomial.X ^ d - Polynomial.C ((r : ℂ)^d)).Separable :=
    Polynomial.separable_X_pow_sub_C _ hn hp
  have num := Polynomial.natDegree_eq_card_roots
    (IsAlgClosed.splits (Polynomial.X ^ d - Polynomial.C ((r : ℂ)^d)))
  rw [Polynomial.map_id] at num
  rw [Z,if_neg h,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),
    ← num,
    Polynomial.natDegree_X_pow_sub_C]

theorem mem_Z {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 0 < d) (x : ℂ) :
    x ∈ Z r d ↔ (x / (r : ℂ)) ^ d = 1 := by
  have h := (Polynomial.monic_X_pow_sub_C ((r : ℂ)^d) hd.ne').ne_zero
  rw [Z,if_neg hd.ne',Multiset.mem_toFinset,Polynomial.mem_roots h,Polynomial.IsRoot,
    Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    sub_eq_zero,div_pow,div_eq_one_iff_eq (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr.ne'))]

theorem circle {r : ℝ} (hr : 0 < r) (d : ℕ) (x : ℂ) (hx : x ∈ Z r d) : ‖x‖ = r := by
  by_cases h : d = 0
  · simp [Z,h] at hx
  have e := (mem_Z hr (Nat.pos_of_ne_zero h) x).mp hx
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero d (Complex.ofReal_ne_zero.mpr hr.ne'))] at e
  have en := congrArg norm e
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at en
  exact (pow_left_inj₀ (norm_nonneg x) hr.le h).mp en

/-- Equality in the finite triangle inequality. After division by the total,
each term lies on the nonnegative real ray. -/
theorem aligned {I : Type*} [Fintype I] (f : I → ℂ) (s : ℂ) (hs : s ≠ 0)
    (sum : ∑ i, f i = s) (bound : ∑ i, ‖f i‖ ≤ ‖s‖) (i : I) :
    f i / s = (‖f i / s‖ : ℂ) := by
  let g (j : I) := f j / s
  have low (j : I) := Complex.re_le_norm (g j)
  have le : ∑ j, ‖g j‖ ≤ ∑ j, (g j).re := by
    rw [← Complex.re_sum]
    simp only [g,norm_div,← Finset.sum_div,sum,div_self hs,Complex.one_re]
    exact (div_le_one (norm_pos_iff.mpr hs)).mpr bound
  have eq : (g i).re = ‖g i‖ := by
    by_contra h
    exact (not_lt_of_ge le) (Finset.sum_lt_sum (fun j _ => low j)
      ⟨i,Finset.mem_univ i,lt_of_le_of_ne (low i) h⟩)
  have z : (g i).im = 0 := by
    have e := Complex.normSq_eq_norm_sq (g i)
    rw [Complex.normSq_apply,eq] at e
    nlinarith
  change g i = (‖g i‖ : ℂ)
  exact Complex.ext eq (by simpa using z)

local notation "CM[" M "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) M
local notation "RM[" M "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) M

/-- A positive diagonal entry of the nth power forces the normalized
eigenphase to have nth power one, at a coordinate of maximal ratio. -/
theorem return_phase {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℕ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ = r)
    (x : I → ℂ) (ex : CM[M] *ᵥ x = z • x)
    (v : I → ℝ) (ev : RM[M] *ᵥ v = r • v) (i : I) (hi : x i ≠ 0)
    (c : ℝ) (he : ‖x i‖ = c * v i) (le : ∀ j, ‖x j‖ ≤ c * v j)
    (n : ℕ) (p : 0 < (M ^ n) i i) : (z / (r : ℂ)) ^ n = 1 := by
  have zn := norm_pos_iff.mp (hr.trans_eq hz.symm)
  have cx : CM[M] ^ n *ᵥ x = z ^ n • x := by
    clear p
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Matrix.mulVec_mulVec,ex,Matrix.mulVec_smul,ih,smul_smul,← pow_succ']
  have rv : RM[M] ^ n *ᵥ v = r ^ n • v := by
    clear p cx
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← Matrix.mulVec_mulVec,ev,Matrix.mulVec_smul,ih,smul_smul,← pow_succ']
  rw [← map_pow] at cx rv
  let f (j : I) := ((M ^ n) i j : ℂ) * x j
  have e : ∑ j, f j = z ^ n * x i := congrFun cx i
  have re : ∑ j, ((M ^ n) i j : ℝ)*v j = r ^ n * v i := congrFun rv i
  have b : ∑ j, ‖f j‖ ≤ ‖z ^ n * x i‖ := by
    rw [norm_mul,norm_pow,hz,he,mul_left_comm,← re,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_left_comm c]
    unfold f
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (le j) (Nat.cast_nonneg _)
  have a := aligned f _ (mul_ne_zero (pow_ne_zero _ zn) hi) e b i
  let m := (M ^ n) i i
  have mp : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  have cancel : f i / (z ^ n * x i) = (m : ℂ) / z ^ n :=
    mul_div_mul_right _ _ hi
  rw [cancel,norm_div,norm_pow,hz,Complex.norm_natCast,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_pow] at a
  have pr := pow_ne_zero n (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [div_pow,div_eq_one_iff_eq pr]
  exact (mul_left_cancel₀ mp ((div_eq_div_iff (pow_ne_zero n zn) pr).mp a)).symm

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E) {S : Set V}

/-- The phase condition uses the period in the ambient named-edge graph. -/
theorem necessary (crit : Critical G S) {z : ℂ} (hz : ‖z‖ = rho G)
    (eig : z ∈ spectrum ℂ CM[(G.induced S).adj]) :
    (z / (rho G : ℂ)) ^ period G S = 1 := by
  let M := (G.induced S).adj
  have cy := critical_cyclic crit
  obtain ⟨_,_,v,hv,ev⟩ := ComponentPerron.component_perron G cy
  have rad : rho (G.induced S) = rho G := (inside_induced G S).symm.trans crit.2.2
  change RM[M] *ᵥ v = rho (G.induced S) • v at ev
  rw [rad] at ev
  rw [← Matrix.spectrum_toLin'] at eig
  obtain ⟨x,hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr eig).exists_hasEigenvector
  have ex : CM[M] *ᵥ x = z • x := hx.apply_eq_smul
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx.2
  haveI : Nonempty S := ⟨j⟩
  obtain ⟨i,_,big⟩ := Finset.exists_max_image Finset.univ
    (fun a => ‖x a‖ / v a) Finset.univ_nonempty
  let c := ‖x i‖ / v i
  have le (k : S) : ‖x k‖ ≤ c*v k :=
    (div_le_iff₀ (hv k)).mp (big k (Finset.mem_univ k))
  have hi : x i ≠ 0 := by
    intro h
    have q := le j
    have bad := (norm_pos_iff.mpr hj).trans_le q
    simp [c,h] at bad
  rw [period_eq G crit.1 i.property, vertexPeriod, ← orderOf_dvd_iff_pow_eq_one]
  apply Nat.dvd_setGcd_iff.mpr
  intro n hn
  rw [orderOf_dvd_iff_pow_eq_one]
  apply return_phase M crit.2.1 hz x ex v ev i hi c (div_mul_cancel₀ _ (hv i).ne').symm le
  unfold M
  rw [InternalWalks.scc_pow G crit.1,InternalWalks.pow_pos_iff]
  exact hn.2

/-- Off multiples of the period the induced adjacency has zero power trace. -/
theorem trace_support (hs : G.isSCC S) (n : ℕ) (hn : 0 < n)
    (nd : ¬ period G S ∣ n) : (CM[(G.induced S).adj] ^ n).trace = 0 := by
  rw [← map_pow]
  apply Finset.sum_eq_zero
  intro i _
  change ((((G.induced S).adj ^ n) i i : ℕ) : ℂ) = 0
  rw [InternalWalks.scc_pow G hs]
  apply Nat.cast_eq_zero.mpr
  by_contra ne
  exact nd (period_dvd G i.property ⟨hn,
    (InternalWalks.pow_pos_iff G _ _ _).mp (Nat.pos_of_ne_zero ne)⟩)

/-- Rotation preserves multiplicities because the positive moments determine
the multiset away from zero. No Jordan basis is needed. -/
theorem rotation {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ)
    {d : ℕ} (support : ∀ n : ℕ, 0 < n → ¬ d ∣ n → (B ^ n).trace = 0)
    {u : ℂ} (hu : u ≠ 0) (phase : u^d = 1) {x : ℂ} (hx : x ≠ 0) :
    B.charpoly.rootMultiplicity (x*u) = B.charpoly.rootMultiplicity x := by
  let s := B.charpoly.roots
  have inv : (s.map (fun z => z*u)).filter (· ≠ 0) = s.filter (· ≠ 0) := by
    apply MatrixProbe.moments
    intro k
    rw [Multiset.map_map]
    simp only [Function.comp_def,mul_pow,Multiset.sum_map_mul_right]
    unfold s
    rw [← TraceAssembly.trace_pow]
    by_cases h : d ∣ k+1
    · obtain ⟨m,hm⟩ := h
      have e : u^(k+1) = 1 := by rw [hm,pow_mul,phase,one_pow]
      rw [e,mul_one]
    · rw [support _ (Nat.succ_pos _) h,zero_mul]
  have count (l : Multiset ℂ) :
      (l.map (fun z => z*u)).count (x*u) = l.count x := by
    induction l using Multiset.induction_on with
    | empty => simp
    | @cons z l ih =>
      rw [Multiset.map_cons,Multiset.count_cons,Multiset.count_cons,ih]
      simp [mul_left_inj' hu]
  rw [← Polynomial.count_roots, ← Polynomial.count_roots]
  change s.count (x*u) = s.count x
  rw [← Multiset.count_filter_of_pos (s := s) (p := (· ≠ 0)) (mul_ne_zero hx hu),
    ← inv, Multiset.count_filter_of_pos (p := (· ≠ 0)) (mul_ne_zero hx hu), count]

theorem simple (crit : Critical G S) {z : ℂ} (hz : z ≠ 0)
    (phase : (z / (rho G : ℂ)) ^ period G S = 1) :
    ((IntegerFactor.factor (G.induced S).adj).map (Int.castRingHom ℂ)).rootMultiplicity z = 1 := by
  obtain ⟨ne,powers⟩ := InternalWalks.cyclic_inputs G (critical_cyclic crit)
  letI : Nonempty S := ne
  have rn := Complex.ofReal_ne_zero.mpr crit.2.1.ne'
  have rot := rotation CM[(G.induced S).adj] (trace_support G crit.1)
    (div_ne_zero hz rn) phase rn
  rw [mul_div_cancel₀ _ rn] at rot
  rw [CriticalRoot.factor_rootMultiplicity _ hz,rot]
  have rad : rho (G.induced S) = rho G := (inside_induced G S).symm.trans crit.2.2
  rw [← rad]
  exact PerronSimple.rootMultiplicity _ powers

/-- The full peripheral law of an individual critical component. -/
theorem block (crit : Critical G S) (z : ℂ) (hz : ‖z‖ = rho G) :
    ((IntegerFactor.factor (G.induced S).adj).map (Int.castRingHom ℂ)).rootMultiplicity z =
      if z ∈ Z (rho G) (period G S) then 1 else 0 := by
  have zn := norm_pos_iff.mp (crit.2.1.trans_eq hz.symm)
  have e := mem_Z crit.2.1 (period_pos G (critical_cyclic crit)) z
  by_cases h : z ∈ Z (rho G) (period G S)
  · rw [if_pos h]
    exact simple G crit zn (e.mp h)
  rw [if_neg h,CriticalRoot.factor_rootMultiplicity _ zn]
  apply Polynomial.rootMultiplicity_eq_zero
  exact fun root => h (e.mpr (necessary G crit hz (Matrix.mem_spectrum_of_isRoot_charpoly root)))

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- Collision additivity at T detects the actual first-difference projections
in every compatible depth, with no spectrum hypothesis. -/
theorem uniform {T : ℕ} (hT : 1 ≤ T) (hR : 0 < R f) :
    (fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) -
      (T:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =o[atTop] (fun n => R f ^ n) ↔
    ∀ (t : Depth) (j : Layer t), j.val ≤ T → UniformPeriods.Matched f t j := by
  apply UniformPeriods.uniform_iff f hT hR
    (weight := fun d z => if z ∈ Z (R f) d then 1 else 0)
  apply UniformPeriods.of_blocks f hR (Z (R f)) (size hR) (circle hR)
  intro X Y _ _ _ J eq D crit z hz
  rw [← eq] at hz ⊢
  exact block J crit z hz

/-- One strictly smaller rate works simultaneously through T. -/
theorem smaller {T : ℕ} (hT : 1 ≤ T) (hR : 0 < R f)
    (match_all : ∀ (t : Depth) (j : Layer t), j.val ≤ T → UniformPeriods.Matched f t j) :
    ∃ θ : ℝ, 0 < θ ∧ θ < R f ∧ ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (fun n : ℕ => (collisionSeq f ⟨r⟩ n : ℝ) -
        (r:ℝ) * (collisionSeq f ⟨1⟩ n : ℝ)) =O[atTop] (fun n => θ ^ n) :=
  UniformPeriods.errors f hT hR ((uniform f hT hR).mpr match_all)

end P2A.PeripheralBlocks
