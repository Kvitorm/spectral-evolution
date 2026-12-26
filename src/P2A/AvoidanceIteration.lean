import P2A.AvoidanceBlock

/-! Iterated avoidance in scan order. Parallel edges keep their names until
the final image. A spatial forbidden block must first be reversed. -/
namespace P2A.AvoidanceIteration
open P2A.Core P2A.Walks P2A.LabelCounts P2A.AvoidanceBlock Matrix
open scoped Matrix.Norms.Operator
universe u v w
variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (label : E → A)
local notation "R[" M "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) M

/-- Prefix length on the right of addition permits structural recursion. -/
def glue {x y z : V} {m n : ℕ} (p : G.Walk x y m) (q : G.Walk y z n) :
    G.Walk x z (n + m) :=
  match p with
  | .nil _ => q
  | .cons e t => .cons e (glue t q)

/-- Recover both named pieces and their exact scan order. -/
theorem cut (m n : ℕ) {x z : V} (r : G.Walk x z (n + m)) :
    ∃ y, ∃ p : G.Walk x y m, ∃ q : G.Walk y z n,
      glue G p q = r ∧ List.ofFn (read G label r) =
        List.ofFn (read G label p) ++ List.ofFn (read G label q) := by
  induction m generalizing x with
  | zero => exact ⟨x, .nil x, r, rfl, by simp [P2A.LabelCounts.read]⟩
  | succ m ih =>
    cases r with
    | cons e t =>
      obtain ⟨y,p,q,h,h'⟩ := ih t
      exact ⟨y, .cons e p, q, by rw [glue, h],
        by simp [P2A.LabelCounts.read, List.ofFn_succ, h']⟩

variable [DecidableEq V] {k : ℕ} (a : Word A ⟨k⟩)
attribute [local instance] P2A.Walks.walkEnum

/-- Separate avoidance is necessary. The image may also contain walks
with a hit across the cut, so only an upper bound follows. -/
theorem count_cut (m n : ℕ) (x z : V) :
    avoidingCount G label a (n + m) x z ≤
      ∑ y, avoidingCount G label a m x y * avoidingCount G label a n y z := by
  classical
  let good (l : ℕ) (i j : V) := Finset.univ.filter fun p : G.Walk i j l =>
    ¬ List.IsInfix (List.ofFn a) (List.ofFn (read G label p))
  let pairs := Finset.univ.sigma fun y => good m x y ×ˢ good n y z
  let f : (Σ y, G.Walk x y m × G.Walk y z n) → G.Walk x z (n + m) :=
    fun t => glue G t.2.1 t.2.2
  have sub : good (n+m) x z ⊆ pairs.image f := by
    intro r hr
    obtain ⟨y,p,q,h,eq⟩ := cut G label m n r
    have miss := (Finset.mem_filter.mp hr).2
    rw [eq] at miss
    refine Finset.mem_image.mpr ⟨⟨y,p,q⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨l,b,hb⟩
      apply miss
      exact ⟨l, b ++ List.ofFn (read G label q), by simp [← hb, List.append_assoc]⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨l,b,hb⟩
      apply miss
      exact ⟨List.ofFn (read G label p) ++ l, b, by simp [← hb, List.append_assoc]⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  simp only [pairs, Finset.card_sigma, Finset.card_product]
  exact le_rfl

/-- Use the terminal vertex of the prefix as the new starting vertex. -/
theorem weight_cut (m n : ℕ) (v : V → ℝ) (hv : ∀ x, 0 < v x) (x : V) :
    avoidingWeight G label a (n + m) v x ≤
      ∑ y, (avoidingCount G label a m x y : ℝ) * avoidingWeight G label a n v y := by
  unfold avoidingWeight
  calc
    _ ≤ ∑ z, (↑(∑ y, avoidingCount G label a m x y *
        avoidingCount G label a n y z) : ℝ) * v z :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (count_cut G label a m n x z)) (hv z).le
    _ = _ := by
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]

/-- Each full block costs one factor. A short remainder costs no loss. -/
theorem iterate_weight {L : ℕ} (hL : 0 < L) {δ s : ℝ} (hd : δ < 1)
    {v : V → ℝ} (hs : 0 < s) (hv : ∀ x, 0 < v x) (he : R[G.adj] *ᵥ v = s • v)
    (loss : ∀ x, avoidingWeight G label a L v x ≤ (1 - δ) * s ^ L * v x)
    (n : ℕ) (x : V) :
    avoidingWeight G label a n v x ≤ (1 - δ) ^ (n / L) * s ^ n * v x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases short : n < L
    · rw [Nat.div_eq_of_lt short, pow_zero, one_mul, ← full_weight G he]
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ?_) (hv y).le
      rw [P2A.Walks.pow_apply]
      exact Finset.card_le_univ _
    · let t := n - L
      have ht : t < n := by unfold t; omega
      have hn : n = t + L := by unfold t; omega
      let b := (1 - δ) ^ (t / L) * s ^ t
      have hb : 0 ≤ b := mul_nonneg (pow_nonneg (sub_nonneg.mpr hd.le) _) (pow_nonneg hs.le _)
      rw [hn, Nat.add_div_right t hL]
      apply (weight_cut G label a L t v hv x).trans
      calc
        _ ≤ ∑ y, (avoidingCount G label a L x y : ℝ) * (b * v y) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih t ht y) (Nat.cast_nonneg _)
        _ = b * avoidingWeight G label a L v x := by
          rw [avoidingWeight, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
        _ ≤ b * ((1 - δ) * s ^ L * v x) := mul_le_mul_of_nonneg_left (loss x) hb
        _ = _ := by unfold b; rw [pow_succ, pow_add]; ring

variable [decA : DecidableEq A]

/-- A distinct name has at least one named realization. -/
theorem names_le (n : ℕ) :
    ((language G label n).filter fun w =>
      ¬ List.IsInfix (List.ofFn a) (List.ofFn w)).card ≤
      ∑ x, ∑ y, avoidingCount G label a n x y := by
  classical
  have dec_eq : decA = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst decA
  let paths := Finset.univ.sigma fun x => Finset.univ.sigma fun y =>
    Finset.univ.filter fun p : G.Walk x y n =>
      ¬ List.IsInfix (List.ofFn a) (List.ofFn (read G label p))
  have cover : ((language G label n).filter fun w =>
      ¬ List.IsInfix (List.ofFn a) (List.ofFn w)) ⊆ paths.image (word G label) := by
    intro w hw
    obtain ⟨hw,hm⟩ := Finset.mem_filter.mp hw
    obtain ⟨⟨x,y,p⟩,rfl⟩ := (mem_language G label w).mp hw
    exact Finset.mem_image.mpr ⟨⟨x,y,p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩⟩, rfl⟩
  apply (Finset.card_le_card cover).trans
  apply Finset.card_image_le.trans
  simp only [paths, Finset.card_sigma, avoidingCount]
  exact le_rfl

/-- The same L and δ work for all positive right eigenpairs.
The constant for distinct names depends on the weight vector, never on n. -/
theorem uniform_iteration (hc : G.cyclic Set.univ) (hk : 0 < k)
    (ha : a ∈ language G label k) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (s : ℝ) (v : V → ℝ), 0 < s → (∀ x, 0 < v x) → R[G.adj] *ᵥ v = s • v →
        (∀ n x, avoidingWeight G label a n v x ≤ (1 - δ) ^ (n / L) * s ^ n * v x) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
          (((language G label n).filter fun w =>
            ¬ List.IsInfix (List.ofFn a) (List.ofFn w)).card : ℝ) ≤
              C * ((1 - δ) ^ (n / L) * s ^ n) := by
  obtain ⟨L,hL,δ,hδ,hd,loss⟩ := uniform_avoidance G label hc a hk ha
  refine ⟨L,hL,δ,hδ,hd,?_⟩
  intro s v hs hv he
  have bound := iterate_weight G label a hL hd hs hv he (loss s v hs hv he)
  obtain ⟨i,_,_⟩ := hc.2
  have ne : (Finset.univ : Finset V).Nonempty := ⟨i, Finset.mem_univ _⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ v ne
  refine ⟨bound, (∑ x, v x) / v j, div_pos (Finset.sum_pos (fun x _ => hv x) ne) (hv j), ?_⟩
  intro n
  rw [div_mul_eq_mul_div, le_div_iff₀ (hv j)]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (names_le G label a n)) (hv j).le).trans
  simp only [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_comm (v x)]
  exact le_trans (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hj y (Finset.mem_univ _)) (Nat.cast_nonneg _)) (bound n x)

end P2A.AvoidanceIteration
