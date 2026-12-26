import P2A.ChainRate
import P2A.ComponentPerron

/-! Height at a positive real Perron root, with complex generalized kernels.
The shift acts on column vectors by outgoing sums. -/
namespace P2A.JordanHeight

open P2A.Core P2A.CriticalLift P2A.PeriodSupport P2A.LiftReach P2A.LiftChains
open Module LinearMap Matrix
open scoped Classical Matrix.Norms.Operator P2A.TopTransport
universe u v

section Index
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- Stabilization is detected by the first equality of successive nullities. -/
theorem flat (D : Module.End ℂ X) (n : ℕ) :
    finrank ℂ (ker (D ^ n)) = finrank ℂ (ker (D ^ (n+1))) ↔
      ∀ x, (D ^ (n+1)) x = 0 → (D ^ n) x = 0 := by
  have le : ker (D ^ n) ≤ ker (D ^ (n+1)) := by
    intro x hx
    rw [mem_ker] at hx ⊢
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  constructor
  · intro eq x hx
    have same := Submodule.eq_of_le_of_finrank_eq le eq
    exact mem_ker.mp (same.symm ▸ (mem_ker.mpr hx : x ∈ ker (D ^ (n+1))))
  · intro h
    have eq := le_antisymm le (show ker (D ^ (n+1)) ≤ ker (D ^ n) from
      fun x hx => mem_ker.mpr (h x (mem_ker.mp hx)))
    rw [eq]

theorem stabilizes (D : Module.End ℂ X) :
    ∃ n : ℕ, finrank ℂ (ker (D ^ n)) = finrank ℂ (ker (D ^ (n+1))) := by
  by_contra! h
  have bound : ∀ n : ℕ, n ≤ finrank ℂ (ker (D ^ n)) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have le : ker (D ^ n) ≤ ker (D ^ (n+1)) := by
        intro x hx
        rw [mem_ker] at hx ⊢
        rw [pow_succ', Module.End.mul_apply, hx, map_zero]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
        (lt_of_le_of_ne (Submodule.finrank_mono le) (h n)))
  have := (bound (finrank ℂ X + 1)).trans (Submodule.finrank_le _)
  omega

/-- D is already shifted by the eigenvalue. Zero means no primary part. -/
noncomputable def index (D : Module.End ℂ X) : ℕ := Nat.find (stabilizes D)

/-- The index is exactly the largest Jordan chain length, with the zero
case represented by a vacuous witness. A chain is read from its top vector. -/
theorem longest (D : Module.End ℂ X) (n : ℕ) :
    n < index D ↔ ∃ x, (D ^ (n+1)) x = 0 ∧ (D ^ n) x ≠ 0 := by
  constructor
  · intro h
    have v := Nat.find_min (stabilizes D) (show n < Nat.find _ from h)
    rw [flat] at v
    push_neg at v
    exact v
  · rintro ⟨x,hx,ne⟩
    by_contra! le
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le le
    have eq := (flat D (index D)).mp (Nat.find_spec (stabilizes D))
    apply ne
    rw [hk, pow_add, Module.End.mul_apply]
    apply eq
    rw [← Module.End.mul_apply, ← pow_add, show index D + 1 + k = n+1 by omega]
    exact hx

end Index

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
  (G : Graph V E)

local notation "M[" g "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) (Graph.adj g)
local notation "Z[" g "]" => RingHom.mapMatrix (Nat.castRingHom ℂ) (Graph.adj g)

/-- The actual complex shift at the positive real radius. -/
noncomputable def shift : Module.End ℂ (V → ℂ) :=
  Matrix.toLin' Z[G] - (rho G : ℂ) • 1

noncomputable def realShift : Module.End ℝ (V → ℝ) :=
  Matrix.toLin' M[G] - rho G • 1

/-- Real and imaginary parts separately intertwine every shifted power. -/
theorem parts (n : ℕ) (x : V → ℂ) :
    (fun i => ((shift G ^ n) x i).re) = (realShift G ^ n) (fun i => (x i).re) ∧
    (fun i => ((shift G ^ n) x i).im) = (realShift G ^ n) (fun i => (x i).im) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, ← ih.1, ← ih.2]
    generalize (shift G ^ n) x = y
    constructor <;> funext i <;>
      simp [shift, realShift, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

theorem real_flat (n : ℕ) :
    index (shift G) ≤ n ↔ ∀ x, (realShift G ^ (n+1)) x = 0 → (realShift G ^ n) x = 0 := by
  constructor
  · intro le x hx
    let v := fun i => (x i : ℂ)
    have hi : (shift G ^ (n+1)) v = 0 := by
      obtain ⟨a,b⟩ := parts G (n+1) v
      funext i
      apply Complex.ext
      · simpa [v,hx] using congrFun a i
      · have zero : (fun i => (v i).im) = 0 := by funext j; simp [v]
        rw [zero,map_zero] at b
        exact congrFun b i
    have lo : (shift G ^ n) v = 0 := by
      by_contra ne
      exact (not_lt.mpr le) ((longest _ _).mpr ⟨v,hi,ne⟩)
    simpa [v,lo] using (parts G n v).1.symm
  · intro h
    by_contra! lt
    obtain ⟨v,hv,ne⟩ := (longest _ _).mp lt
    obtain ⟨a,b⟩ := parts G (n+1) v
    rw [hv] at a b
    have r := h _ a.symm
    have s := h _ b.symm
    apply ne
    funext i
    exact Complex.ext (congrFun ((parts G n v).1.trans r) i)
      (congrFun ((parts G n v).2.trans s) i)

/-- Left Perron weights on every component, including a loopless singleton. -/
theorem weights {S : Set V} (hs : G.isSCC S) :
    ∃ u : S → ℝ, (∀ i, 0 < u i) ∧
      u ᵥ* M[G.induced S] = inside G S • u := by
  by_cases cy : G.cyclic S
  · obtain ⟨ne,reach⟩ := InternalWalks.cyclic_inputs G cy
    letI := ne
    obtain ⟨_,_,_,u,_,hu,_,h⟩ := Positive.positive_eigenvectors (G.induced S).adj reach
    rw [inside_induced]
    exact ⟨u,hu,h⟩
  · have iz : inside G S = 0 := by
      unfold inside
      rw [(BlockComparison.acyclic_zero hs cy).2, ENNReal.toReal_zero]
    refine ⟨fun _ => 1,fun _ => one_pos,?_⟩
    rw [InternalWalks.acyclic_zero G hs cy, iz]
    simp

/-- A nonzero local eigenvector at the ambient positive radius forces
criticality. Simplicity excludes any local predecessor under the shift. -/
theorem terminal {S : Set V} (hs : G.isSCC S) (pos : 0 < rho G)
    (x : S → ℝ) (ne : x ≠ 0) (eig : M[G.induced S] *ᵥ x = rho G • x) :
    Critical G S ∧ ∀ y : S → ℝ, M[G.induced S] *ᵥ y - rho G • y ≠ x := by
  let B := M[G.induced S]
  obtain ⟨u,hu,hl⟩ := weights G hs
  let a : S → ℝ := fun i => |x i|
  have hpos : 0 < u ⬝ᵥ a := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hu j).le (abs_nonneg _))
      ⟨i,Finset.mem_univ i,mul_pos (hu i) (abs_pos.mpr hi)⟩
  have bound : rho G • (u ⬝ᵥ a) ≤ inside G S • (u ⬝ᵥ a) := by
    rw [← dotProduct_smul, ← smul_dotProduct, ← hl, ← Matrix.dotProduct_mulVec]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hu i).le
    change rho G * |x i| ≤ (B *ᵥ a) i
    have e : (B *ᵥ x) i = rho G * x i := congrFun eig i
    rw [← abs_of_pos pos, ← abs_mul, ← e]
    unfold Matrix.mulVec dotProduct
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    have h : 0 ≤ B i j := Nat.cast_nonneg _
    rw [abs_mul,abs_of_nonneg h]
  simp only [smul_eq_mul] at bound
  have eq := le_antisymm (inside_le hs) (le_of_mul_le_mul_right bound hpos)
  have crit : Critical G S := ⟨hs,pos,eq⟩
  refine ⟨crit,?_⟩
  obtain ⟨neS,reach⟩ := InternalWalks.cyclic_inputs G (critical_cyclic crit)
  letI := neS
  obtain ⟨_,_,v,_,hv,_,he,_⟩ := Positive.positive_eigenvectors (G.induced S).adj reach
  have rad := (inside_induced G S).symm.trans eq
  change B *ᵥ v = rho (G.induced S) • v at he
  rw [rad] at he
  have hx : x ∈ Module.End.eigenspace B.mulVecLin (rho G) :=
    Module.End.mem_eigenspace_iff.mpr eig
  rw [PerronSimple.eigenspace_eq_span (G.induced S).adj reach hv he,
    Submodule.mem_span_singleton] at hx
  obtain ⟨b,hb⟩ := hx
  have pair : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  intro y hy
  have zero : u ⬝ᵥ x = 0 := by
    rw [← hy,dotProduct_sub,Matrix.dotProduct_mulVec,hl,eq,smul_dotProduct,
      dotProduct_smul,sub_self]
  rw [← hb,dotProduct_smul,smul_eq_mul] at zero
  exact ne (hb.symm.trans (by rw [(mul_eq_zero.mp zero).resolve_right pair.ne',zero_smul]))

/-- Internal and external summands of one row. -/
theorem split (S : Set V) (x : V → ℝ) (i : S) :
    (M[G] *ᵥ x) i.val =
      (M[G.induced S] *ᵥ fun j : S => x j.val) i +
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ S), (G.adj i.val j : ℝ) * x j := by
  let g := fun j => (G.adj i.val j : ℝ) * x j
  have h : (M[G.induced S] *ᵥ fun j : S => x j.val) i =
      ∑ j : V, if j ∈ S then g j else 0 := by
    apply Fintype.sum_of_injective (fun j : S => j.val) Subtype.val_injective
    · intro j hj
      exact if_neg fun h => hj ⟨⟨j,h⟩,rfl⟩
    · intro j
      rw [if_pos j.property]
      change ((G.induced S).adj i j : ℝ) * x j.val = _
      rw [InternalWalks.adj_apply]
  rw [h,← Finset.sum_filter]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ S) g).symm

theorem local_shift (S : Set V) (x : V → ℝ)
    (zero : ∀ i ∈ S, ∀ j, G.reach i j → j ∉ S → x j = 0) :
    (fun i : S => realShift G x i.val) =
      M[G.induced S] *ᵥ (fun j : S => x j.val) - rho G • (fun j : S => x j.val) := by
  funext i
  change (M[G] *ᵥ x) i.val - rho G * x i.val = _
  rw [split G S x i]
  have hz : ∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
      (G.adj i.val j : ℝ) * x j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    by_cases h : G.adj i.val j = 0
    · simp [h]
    have reach : G.reach i.val j := ⟨1,(InternalWalks.pow_pos_iff G _ _ _).mp
      (by rw [pow_one]; exact Nat.pos_of_ne_zero h)⟩
    rw [zero _ i.property j reach (Finset.mem_filter.mp hj).2,mul_zero]
  rw [hz,add_zero]
  rfl

/-- Descend through the last nonzero support in a reachable cone. A
predecessor cannot be supported on the same terminal block alone. -/
theorem extract (pos : 0 < rho G) (x : V → ℝ) (k : ℕ) (i : V)
    (nz : (realShift G ^ k) x i ≠ 0)
    (top : ∀ j, G.reach i j → (realShift G ^ (k+1)) x j = 0) :
    ∃ cs, Chain G cs ∧ cs.length = k+1 ∧ ∀ S ∈ cs, ∃ y ∈ S, G.reach i y := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    let v := (realShift G ^ k) x
    obtain ⟨y,hy,iy,last⟩ := minimal_reachable G {a | v a ≠ 0} (x:=i) nz
    let S := G.component y
    have ys : y ∈ S := ⟨self_reach G _,self_reach G _⟩
    have hs : G.isSCC S := ⟨y,rfl⟩
    have out : ∀ a ∈ S, ∀ b, G.reach a b → b ∉ S → v b = 0 := by
      intro a ha b ab no
      by_contra h
      have yb := reach_trans G ha.1 ab
      exact no ⟨yb,last b h yb⟩
    have eig : M[G.induced S] *ᵥ (fun a : S => v a.val) =
        rho G • (fun a : S => v a.val) := by
      apply sub_eq_zero.mp
      rw [← local_shift G S v out]
      funext a
      have h := top a.val (reach_trans G iy a.property.1)
      rw [pow_succ',Module.End.mul_apply] at h
      exact h
    have ne : (fun a : S => v a.val) ≠ 0 := fun e => hy (congrFun e ⟨y,ys⟩)
    obtain ⟨crit,strict⟩ := terminal G hs pos _ ne eig
    cases k with
    | zero =>
      exact ⟨[S],chain_cons.mpr ⟨crit,by simp,by simp,nil_chain G⟩,rfl,
        by simpa using (show ∃ a ∈ S, G.reach i a from ⟨y,ys,iy⟩)⟩
    | succ n =>
      let w := (realShift G ^ n) x
      have more : ¬ (∀ a ∈ S, ∀ b, G.reach a b → b ∉ S → w b = 0) := by
        intro h
        apply strict (fun a => w a.val)
        rw [← local_shift G S w h]
        simp only [v,w,pow_succ' (realShift G) n,Module.End.mul_apply]
      push_neg at more
      obtain ⟨a,ha,b,ab,bs,bn⟩ := more
      obtain ⟨cs,hcs,len,fromb⟩ := ih n (by omega) b bn (by
        intro j bj
        exact out a ha j (reach_trans G ab bj)
          (fun hj => bs ⟨reach_trans G ha.1 ab,reach_trans G bj hj.2⟩))
      have no : S ∉ cs := by
        intro mem
        obtain ⟨z,hz,bz⟩ := fromb S mem
        exact bs ⟨reach_trans G ha.1 ab,reach_trans G bz hz.2⟩
      refine ⟨S::cs,chain_cons.mpr ⟨crit,no,?_,hcs⟩,by simp [len],?_⟩
      · intro D hd
        obtain ⟨z,hz,bz⟩ := fromb D hd
        exact ⟨a,ha,z,hz,reach_trans G ab bz⟩
      · intro D hd
        rcases List.mem_cons.mp hd with rfl | mem
        · exact ⟨y,ys,iy⟩
        obtain ⟨z,hz,bz⟩ := fromb D mem
        exact ⟨z,hz,reach_trans G iy (reach_trans G ha.1 (reach_trans G ab bz))⟩

theorem upper (pos : 0 < rho G) : index (shift G) ≤ maximum G := by
  apply (real_flat G _).mpr
  intro x hx
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨cs,h,len,_⟩ := extract G pos x (maximum G) i hi (fun j _ => congrFun hx j)
  have := le_maximum h
  omega

/-- A positive forcing term above the radius cannot have a negative
solution entry. Test the last component meeting the negative part. -/
theorem nonneg (n : ℝ) (hn : 1 ≤ n) (w : V → ℝ)
    (ineq : ∀ i, n*((M[G] *ᵥ w) i + 1) ≤ (n*rho G+1)*w i) :
    ∀ i, 0 ≤ w i := by
  intro i
  by_contra! hi
  let x := fun j => max (-w j) 0
  have x0 (j) : 0 ≤ x j := le_max_right _ _
  obtain ⟨y,hy,_,last⟩ := minimal_reachable G {a | 0 < x a} (x:=i)
    (lt_of_lt_of_le (neg_pos.mpr hi) (le_max_left _ _))
  let S := G.component y
  have hs : G.isSCC S := ⟨y,rfl⟩
  have ys : y ∈ S := ⟨self_reach G _,self_reach G _⟩
  let v : S → ℝ := fun a => x a.val
  have out : ∀ a ∈ S, ∀ b, G.reach a b → b ∉ S → x b = 0 := by
    intro a ha b ab no
    by_contra h
    have yb := reach_trans G ha.1 ab
    exact no ⟨yb,last b (lt_of_le_of_ne (x0 b) (Ne.symm h)) yb⟩
  have comp (a : S) : (M[G.induced S] *ᵥ v) a = (M[G] *ᵥ x) a.val := by
    have eq := congrFun (local_shift G S x out) a
    change (M[G] *ᵥ x) a.val - rho G * v a = (M[G.induced S] *ᵥ v) a - rho G * v a at eq
    exact (sub_left_inj.mp eq).symm
  have strict (a : S) (p : 0 < v a) :
      rho G*v a < (M[G.induced S] *ᵥ v) a := by
    rw [comp]
    have h : w a.val < 0 := by
      change 0 < max (-w a.val) 0 at p
      exact neg_pos.mp ((lt_max_iff.mp p).resolve_right (lt_irrefl _))
    have e : v a = -w a.val := max_eq_left (neg_pos.mpr h).le
    have ge : -(M[G] *ᵥ w) a.val ≤ (M[G] *ᵥ x) a.val := by
      change (-(M[G] *ᵥ w)) a.val ≤ _
      rw [← Matrix.mulVec_neg]
      apply Finset.sum_le_sum
      exact fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    rw [e]
    apply lt_of_lt_of_le _ ge
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ n)
    linarith [ineq a.val]
  obtain ⟨u,hu,hl⟩ := weights G hs
  have aux : rho G • (u ⬝ᵥ v) < u ⬝ᵥ (M[G.induced S] *ᵥ v) := by
    rw [← dotProduct_smul]
    apply Finset.sum_lt_sum
    · intro j _
      apply mul_le_mul_of_nonneg_left _ (hu j).le
      change rho G*v j ≤ _
      rcases (x0 j.val).eq_or_lt with h | h
      · change 0 = v j at h
        rw [← h,mul_zero]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (x0 k.val)
      · exact (strict j h).le
    · exact ⟨⟨y,ys⟩,Finset.mem_univ _,mul_lt_mul_of_pos_left (strict ⟨y,ys⟩ hy) (hu _)⟩
  simp only [Matrix.dotProduct_mulVec,hl,smul_dotProduct,smul_eq_mul] at aux
  exact aux.not_ge (mul_le_mul_of_nonneg_right (inside_le hs)
    (Finset.sum_nonneg fun j _ => mul_nonneg (hu j).le (x0 j.val)))

/-- A family of supersolutions with a common forcing term. -/
def Forced (n : ℝ) (w : V → ℝ) : Prop :=
  1 ≤ n ∧ (∀ i, 0 ≤ w i) ∧ ∀ i, n*((M[G] *ᵥ w) i + 1) ≤ (n*rho G+1)*w i

/-- Every fixed directed path transports lower bounds against its direction. -/
theorem path_cost (pos : 0 < rho G) {i j : V} (p : G.reach i j) :
    ∃ c : ℝ, 0 < c ∧ ∀ n w, Forced G n w → w j ≤ c * w i := by
  obtain ⟨k,⟨p⟩⟩ := p
  induction p with
  | nil => exact ⟨1,one_pos,fun _ _ _ => by simp⟩
  | cons e _ ih =>
    obtain ⟨c,hc,tail⟩ := ih
    refine ⟨c*(rho G+1),by positivity,?_⟩
    intro n w h
    obtain ⟨hn,hw,ineq⟩ := h
    refine (tail n w ⟨hn,hw,ineq⟩).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc.le
    have edge : 1 ≤ G.adj (G.src e) (G.dst e) := by
      have h := (InternalWalks.pow_pos_iff G _ _ 1).mpr
        ⟨Graph.Walk.cons e (.nil _)⟩
      rwa [pow_one] at h
    have le : w (G.dst e) ≤ (M[G] *ᵥ w) (G.src e) := by
      refine le_trans (le_mul_of_one_le_left (hw _) (show (1:ℝ) ≤ G.adj (G.src e) (G.dst e)
        by exact_mod_cast edge)) ?_
      exact Finset.single_le_sum (f := fun j => (G.adj (G.src e) j : ℝ) * w j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)) (Finset.mem_univ _)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < n)
    linarith [mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ n),
      ineq (G.src e),mul_le_mul_of_nonneg_right hn (hw (G.src e))]

theorem exit_edge {S : Set V} {a z : V} (ha : a ∈ S) (hz : z ∉ S)
    (path : G.reach a z) :
    ∃ i ∈ S, ∃ j ∉ S, 1 ≤ G.adj i j ∧ G.reach j z := by
  obtain ⟨k,⟨p⟩⟩ := path
  induction p with
  | nil => exact (hz ha).elim
  | cons e q ih =>
    by_cases h : G.dst e ∈ S
    · exact ih h hz
    refine ⟨_,ha,_,h,?_,_,⟨q⟩⟩
    have h' := (InternalWalks.pow_pos_iff G _ _ 1).mpr
      ⟨Graph.Walk.cons e (.nil _)⟩
    rwa [pow_one] at h'

/-- The Perron pairing cancels all internal edges. At a critical class
each external contribution, or the constant source, gains a factor n. -/
theorem gain (pos : 0 < rho G) {S : Set V} (crit : Critical G S)
    {a : V} (ha : a ∈ S) (i : S) :
    ∃ c : ℝ, 0 < c ∧ ∀ n w, Forced G n w →
      n * ((∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
        (G.adj i.val j : ℝ)*w j) + 1) ≤ c*w a := by
  obtain ⟨u,hu,hl⟩ := weights G crit.1
  rw [crit.2.2] at hl
  choose d hd hpath using fun k : S => path_cost G pos
    (same_scc G crit.1 ha k.property)
  letI : Nonempty S := ⟨i⟩
  have dp : 0 < u ⬝ᵥ d :=
    Finset.sum_pos (fun j _ => mul_pos (hu j) (hd j)) Finset.univ_nonempty
  refine ⟨(u ⬝ᵥ d)/u i,div_pos dp (hu i),?_⟩
  intro n w h
  let v : S → ℝ := fun j => w j.val
  let b := fun k : S => (∑ j ∈ Finset.univ.filter (fun j => j ∉ S),
    (G.adj k.val j : ℝ)*w j) + 1
  have hb (k : S) : 0 ≤ b k := add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (h.2.1 j)) zero_le_one
  have dot : u ⬝ᵥ (n • (M[G.induced S] *ᵥ v + b)) ≤
      u ⬝ᵥ ((n*rho G+1) • v) := by
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (hu k).le
    have le := h.2.2 k.val
    rw [split G S w k,add_assoc] at le
    exact le
  rw [dotProduct_smul,dotProduct_smul,dotProduct_add,Matrix.dotProduct_mulVec,
    hl,smul_dotProduct] at dot
  have le : n*(u ⬝ᵥ b) ≤ u ⬝ᵥ v := by simp only [smul_eq_mul] at dot; linarith
  have one : u i * b i ≤ u ⬝ᵥ b :=
    Finset.single_le_sum (f:=fun j => u j * b j)
      (fun j _ => mul_nonneg (hu j).le (hb j)) (Finset.mem_univ i)
  have upper : u ⬝ᵥ v ≤ (u ⬝ᵥ d)*w a := by
    unfold dotProduct
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hpath k n w h) (hu k).le
  change n * b i ≤ _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (hu i)).mpr
  rw [mul_assoc,mul_comm (b i)]
  exact (mul_le_mul_of_nonneg_left one (zero_le_one.trans h.1)).trans (le.trans upper)

/-- Concatenate arbitrary connecting paths while charging only the
distinct critical components. -/
theorem charge (pos : 0 < rho G) {S : Set V} {cs : List (Set V)}
    (chain : Chain G (S::cs)) {a : V} (ha : a ∈ S) :
    ∃ c : ℝ, 0 < c ∧ ∀ n w, Forced G n w → n^(cs.length+1) ≤ c*w a := by
  induction cs generalizing a S with
  | nil =>
    obtain ⟨c,hc,h⟩ := gain G pos (chain_cons.mp chain).1 ha ⟨a,ha⟩
    refine ⟨c,hc,?_⟩
    intro n w hw
    simp only [List.length_nil,zero_add,pow_one]
    exact le_trans (le_mul_of_one_le_right (zero_le_one.trans hw.1)
      (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (hw.2.1 j)))) (h n w hw)
  | cons D cs ih =>
    obtain ⟨crit,no,all,tail⟩ := chain_cons.mp chain
    obtain ⟨b,hb,z,hz,bz⟩ := all D (by simp)
    have zs : z ∉ S := by
      intro h
      have e := (scc_eq_component crit.1 h).trans
        (scc_eq_component (chain_cons.mp tail).1.1 hz).symm
      exact no (by simp [e])
    obtain ⟨i,hi,j,hj,edge,path⟩ := exit_edge G hb zs bz
    obtain ⟨c,hc,cost⟩ := path_cost G pos path
    obtain ⟨d,hd,next⟩ := ih tail hz
    obtain ⟨b',hp,step⟩ := gain G pos crit ha ⟨i,hi⟩
    refine ⟨d*c*b',by positivity,?_⟩
    intro n w hw
    have one : w j ≤ (∑ k ∈ Finset.univ.filter (fun k => k ∉ S),
        (G.adj i k : ℝ) * w k) + 1 := by
      apply le_add_of_le_of_nonneg _ zero_le_one
      refine le_trans (le_mul_of_one_le_left (hw.2.1 j)
        (show (1:ℝ) ≤ G.adj i j by exact_mod_cast edge)) ?_
      exact Finset.single_le_sum (f:=fun k => (G.adj i k : ℝ)*w k)
        (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hw.2.1 k))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have nj := (mul_le_mul_of_nonneg_left one (zero_le_one.trans hw.1)).trans (step n w hw)
    rw [List.length_cons,pow_succ']
    calc
      _ ≤ n*(d*w z) := mul_le_mul_of_nonneg_left (next n w hw) (zero_le_one.trans hw.1)
      _ ≤ n*(d*(c*w j)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (cost n w hw) hd.le) (zero_le_one.trans hw.1)
      _ = d*c*(n*w j) := by ring
      _ ≤ d*c*(b'*w a) := mul_le_mul_of_nonneg_left nj (mul_pos hd hc).le
      _ = _ := by ring

omit [DecidableEq V] in
/-- Finite geometric inversion on an individual nilpotent vector. -/
theorem invert (D : Module.End ℝ (V → ℝ)) (k : ℕ) (v : V → ℝ)
    (hv : (D ^ k) v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → ∃ u : V → ℝ,
      u = n • (D u + v) ∧ ∀ i, u i ≤ C * n^k := by
  induction k generalizing v with
  | zero =>
    have e : v = 0 := by simpa using hv
    exact ⟨0,le_rfl,fun _ _ => ⟨0,by simp [e],by simp⟩⟩
  | succ k ih =>
    rw [pow_succ,Module.End.mul_apply] at hv
    obtain ⟨C,hc,h⟩ := ih (D v) hv
    refine ⟨C+‖v‖,by positivity,?_⟩
    intro n hn
    obtain ⟨u,eq,bd⟩ := h n hn
    have hn0 := zero_le_one.trans hn
    refine ⟨n • (u+v),?_,?_⟩
    · rw [map_smul,map_add,← eq]
    intro i
    have le : v i ≤ ‖v‖ := (le_abs_self _).trans (norm_le_pi_norm v i)
    have b : v i ≤ ‖v‖ * n^k := le.trans (le_mul_of_one_le_right (norm_nonneg v) (one_le_pow₀ hn))
    change n*(u i + v i) ≤ _
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (add_le_add (bd i) b) hn0]

/-- A flat kernel produces forced supersolutions of degree at most k,
by solving one range equation. No sharp asymptotics are assumed. -/
theorem solutions (k : ℕ) (le : index (shift G) ≤ k) :
    ∃ C N : ℝ, 0 ≤ C ∧ ∀ n : ℝ, N ≤ n → ∃ w, Forced G n w ∧
      ∀ i, w i ≤ C*n^k := by
  let D := realShift G
  have same : ker (D^k) = ker (D^(k+1)) := by
    apply le_antisymm
    · intro x hx
      rw [mem_ker] at hx ⊢
      rw [pow_succ',Module.End.mul_apply,hx,map_zero]
    · exact fun x hx => (real_flat G k).mp le x hx
  have ranges : range (D^(k+1)) = range (D^k) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [pow_succ]
      rintro _ ⟨x,rfl⟩
      exact ⟨D x,rfl⟩
    · have h1 := LinearMap.finrank_range_add_finrank_ker (D^k)
      have h2 := LinearMap.finrank_range_add_finrank_ker (D^(k+1))
      rw [same] at h1
      omega
  let b : V → ℝ := fun _ => 2
  obtain ⟨y,hy⟩ := (show (D^k) b ∈ range (D^(k+1)) by rw [ranges]; exact ⟨b,rfl⟩)
  rw [pow_succ,Module.End.mul_apply] at hy
  have nil : (D^k) (b - D y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hy.symm
  obtain ⟨C,hc,h⟩ := invert D k (b-D y) nil
  refine ⟨C+‖y‖,1+‖y‖,by positivity,?_⟩
  intro n hn
  have hn1 : 1 ≤ n := by linarith [norm_nonneg y]
  obtain ⟨u,eq,bd⟩ := h n hn1
  let w := u-y
  have hu : u = n • (D w + b) := by
    unfold w
    rw [map_sub,show D u - D y + b = D u + (b - D y) by abel]
    exact eq
  have bound (i : V) : n*((M[G] *ᵥ w) i + 1) ≤ (n*rho G+1)*w i := by
    have h' := congrFun hu i
    change u i = n*((M[G] *ᵥ w) i - rho G*w i + 2) at h'
    have e : w i = u i - y i := rfl
    have ub : y i ≤ ‖y‖ := (le_abs_self _).trans (norm_le_pi_norm y i)
    linarith
  refine ⟨w,⟨hn1,nonneg G n hn1 w bound,bound⟩,?_⟩
  intro i
  have low : -y i ≤ ‖y‖ := (neg_le_abs _).trans (norm_le_pi_norm y i)
  change u i - y i ≤ _
  rw [add_mul,sub_eq_add_neg]
  exact add_le_add (bd i) (low.trans
    (le_mul_of_one_le_right (norm_nonneg y) (one_le_pow₀ hn1)))

theorem lower (pos : 0 < rho G) : maximum G ≤ index (shift G) := by
  let k := index (shift G)
  obtain ⟨C,N,hC,solve⟩ := solutions G k le_rfl
  obtain ⟨cs,hcs,len⟩ := maximum_attained G
  rw [← len]
  cases cs with
  | nil => exact Nat.zero_le _
  | cons S cs =>
    obtain ⟨a,ha⟩ := scc_nonempty (chain_cons.mp hcs).1.1
    obtain ⟨c,hc,step⟩ := charge G pos hcs ha
    by_contra! h
    let n := max N (c*C + 1)
    obtain ⟨w,hw,bd⟩ := solve n (le_max_left _ _)
    have gt : c*C < n := lt_of_lt_of_le (by linarith : c*C < c*C+1) (le_max_right _ _)
    have hpos : 0 < n := zero_lt_one.trans_le hw.1
    have bad : n^(cs.length+1) < n^(cs.length+1) := calc
      _ ≤ c*w a := step n w hw
      _ ≤ c*(C*n^k) := mul_le_mul_of_nonneg_left (bd a) hc.le
      _ = (c*C)*n^k := by ring
      _ < n*n^k := mul_lt_mul_of_pos_right gt (pow_pos hpos _)
      _ = n^(k+1) := (pow_succ' n k).symm
      _ ≤ n^(cs.length+1) := pow_le_pow_right₀ hw.1 h
    exact lt_irrefl _ bad

/-- In any Jordan decomposition, take the top vectors of the blocks at
the chosen eigenvalue. Their chains span the primary space. The least
upper bound of their sizes is precisely the stabilization index. -/
theorem blocks {X I : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (D : Module.End ℂ X) (x : I → X) (d : I → ℕ)
    (kill : ∀ i, (D ^ d i) (x i) = 0)
    (last : ∀ i n, n < d i → (D ^ n) (x i) ≠ 0)
    (span : ∀ y k, (D ^ k) y = 0 →
      y ∈ Submodule.span ℂ {z | ∃ i n, (D ^ n) (x i) = z}) (r : ℕ) :
    index D ≤ r ↔ ∀ i, d i ≤ r := by
  constructor
  · intro le i
    by_contra! h
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d i ≠ 0)
    have hn := kill i
    rw [e] at hn
    have := (longest D n).mpr ⟨x i,hn,last i n (by omega)⟩
    omega
  · intro le
    have sub : Submodule.span ℂ {z | ∃ i n, (D ^ n) (x i) = z} ≤ ker (D ^ r) := by
      apply Submodule.span_le.mpr
      rintro z ⟨i,n,rfl⟩
      change (D^r) ((D^n) (x i)) = 0
      rw [← Module.End.mul_apply,← pow_add]
      obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le ((le i).trans (Nat.le_add_right r n))
      rw [e,add_comm,pow_add,Module.End.mul_apply,kill,map_zero]
    by_contra! h
    obtain ⟨y,eq,ne⟩ := (longest D r).mp h
    exact ne (sub (span y _ eq))

theorem height (pos : 0 < rho G) : index (shift G) = maximum G :=
  le_antisymm (upper G pos) (lower G pos)

theorem transfer_index {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (D : Module.End ℂ X) (E : Module.End ℂ Y)
    (same : ∀ j : ℕ, finrank ℂ (ker (D ^ j)) = finrank ℂ (ker (E ^ j))) :
    index D = index E := by
  apply le_antisymm
  · apply Nat.find_min' (stabilizes D)
    rw [same,same]
    exact Nat.find_spec (stabilizes E)
  · apply Nat.find_min' (stabilizes E)
    rw [← same,← same]
    exact Nat.find_spec (stabilizes D)

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

/-- The literal scan and stack operators have the same nonzero-primary
nullities. H counts stack chains, whereas the index here is literal. -/
theorem actual (pos : 0 < rho (Iterate.Q f ⟨1⟩ (by decide)))
    (t : Depth) (ht : 0 < t.val) :
    index (shift (Iterate.Q f t ht)) = ChainRate.H f t.val ∧
      maximum (Iterate.Q f t ht) = ChainRate.H f t.val := by
  have rq : rho (Iterate.Q f t ht) = rho (Iterate.Q f ⟨1⟩ (by decide)) :=
    RingGrowth.rho_eq_one f t ht
  have rk := IntervalRadius.stack_one f t ht
  have eq : index (shift (Iterate.Q f t ht)) = ChainRate.H f t.val := by
    rw [ChainRate.at_pos f t.val ht]
    refine Eq.trans ?_ (height (Cascade.machine f t).pairGraph (pos.trans_eq rk.symm))
    apply transfer_index
    intro j
    unfold shift
    rw [rq,rk]
    exact (ConcreteDelay.nullity f t ht (z := (rho (Iterate.Q f ⟨1⟩ (by decide)) : ℂ))
      (Complex.ofReal_ne_zero.mpr pos.ne') j).symm
  exact ⟨eq,(height _ (pos.trans_eq rq.symm)).symm.trans eq⟩

end P2A.JordanHeight
