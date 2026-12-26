import P2A.Positive
import P2A.InternalWalks
import P2A.LabelCounts

/-!
# A uniform loss for avoiding one admissible word

Words below are in scan order. For a spatial word use its reversal.
Walks retain individual edge names. The length and loss work for every
positive right eigenpair at once, without aperiodicity or label uniqueness.
-/

namespace P2A.AvoidanceBlock

open P2A.Core P2A.Walks P2A.LabelCounts Matrix
open scoped Matrix.Norms.Operator

universe u v w
variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (label : E → A)

local notation "R[" M "]" => RingHom.mapMatrix (Nat.castRingHom ℝ) M

/-- Concatenation places the labels of the second walk on the right. -/
theorem join_reads {x y z : V} {m n : ℕ} (p : G.Walk x y m) (q : G.Walk y z n) :
    ∃ r : G.Walk x z (m + n),
      List.ofFn (read G label p) ++ List.ofFn (read G label q) =
        List.ofFn (read G label r) := by
  induction p with
  | nil =>
    rw [zero_add]
    exact ⟨q, by simp [P2A.LabelCounts.read]⟩
  | cons e p ih =>
    rw [Nat.succ_add]
    obtain ⟨r, hr⟩ := ih q
    refine ⟨.cons e r, ?_⟩
    simp [P2A.LabelCounts.read, List.ofFn_succ, hr]

/-- There is a walk of every length from each vertex. Its end is free. -/
theorem pad_right (hc : G.cyclic Set.univ) (x : V) (n : ℕ) :
    ∃ y, Nonempty (G.Walk x y n) := by
  have out (i : V) : ∃ e, G.src e = i := by
    obtain ⟨sc, b, hb, k, ⟨loop⟩⟩ := hc
    obtain ⟨m, ⟨p⟩⟩ := P2A.PeriodSupport.same_scc G sc (Set.mem_univ i) hb
    have step : G.Walk i b ((m + k) + 1) :=
      P2A.PeriodSupport.append G (a := m) (b := k + 1) p loop
    cases step with
    | cons e _ => exact ⟨e, rfl⟩
  induction n generalizing x with
  | zero => exact ⟨x, ⟨.nil x⟩⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := out x
    obtain ⟨y, ⟨t⟩⟩ := ih (G.dst e)
    rw [← he]
    exact ⟨y, ⟨.cons e t⟩⟩

variable [DecidableEq V]
attribute [local instance] P2A.Walks.walkEnum

/-- Count the named walks whose scan does not contain the consecutive block. -/
noncomputable def avoidingCount {k : ℕ} (wrd : Word A ⟨k⟩) (n : ℕ) (x y : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : G.Walk x y n =>
    ¬ List.IsInfix (List.ofFn wrd) (List.ofFn (read G label p))).card

/-- A column weight on terminal vertices, with no prescribed endpoint. -/
noncomputable def avoidingWeight {k : ℕ} (wrd : Word A ⟨k⟩) (n : ℕ) (v : V → ℝ)
    (x : V) : ℝ :=
  ∑ y, (avoidingCount G label wrd n x y : ℝ) * v y

/-- The prefix can depend on the start, but the padded length is common. -/
theorem common_hit [DecidableEq A] (hc : G.cyclic Set.univ) {k : ℕ}
    (wrd : Word A ⟨k⟩) (hk : 0 < k) (hw : wrd ∈ language G label k) :
    ∃ L : ℕ, 0 < L ∧ ∀ x, ∃ y, ∃ p : G.Walk x y L,
      List.IsInfix (List.ofFn wrd) (List.ofFn (read G label p)) := by
  obtain ⟨⟨a, b, witness⟩, rfl⟩ := (mem_language G label wrd).mp hw
  have connect (x : V) : ∃ m, Nonempty (G.Walk x a m) :=
    P2A.PeriodSupport.same_scc G hc.1 (Set.mem_univ x) (Set.mem_univ a)
  choose m hm using connect
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ m ⟨a, Finset.mem_univ _⟩
  refine ⟨m i + k, by omega, ?_⟩
  intro x
  obtain ⟨p⟩ := hm x
  have hle := hi x (Finset.mem_univ x)
  obtain ⟨y, ⟨q⟩⟩ := pad_right G hc b (m i - m x)
  have len : m i + k = (m x + k) + (m i - m x) := by omega
  rw [len]
  obtain ⟨t, ht⟩ := join_reads G label p witness
  obtain ⟨r, hr⟩ := join_reads G label t q
  exact ⟨y, r, List.ofFn (read G label p), List.ofFn (read G label q),
    by rw [← hr, ← ht]; rfl⟩

/-- The total over all walks is the corresponding matrix power on a right weight. -/
theorem full_weight {s : ℝ} {v : V → ℝ} (he : R[G.adj] *ᵥ v = s • v) (n : ℕ) (x : V) :
    (∑ y, ((G.adj ^ n) x y : ℝ) * v y) = s ^ n * v x := by
  have hn : (R[G.adj] ^ n) *ᵥ v = s ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ' s]
  simpa only [Matrix.mulVec, dotProduct, P2A.Positive.power_entry,
    Pi.smul_apply, smul_eq_mul] using congrFun hn x

/-- A single walk contributes at least its terminal weight. -/
theorem weight_along {s : ℝ} {v : V → ℝ} (hv : ∀ x, 0 < v x)
    (he : R[G.adj] *ᵥ v = s • v) {x y : V} {n : ℕ} (p : G.Walk x y n) :
    v y ≤ s ^ n * v x := by
  have one : (1 : ℝ) ≤ ((G.adj ^ n) x y : ℝ) := by
    rw [← Nat.cast_one, Nat.cast_le]
    exact (P2A.InternalWalks.pow_pos_iff G x y n).mpr ⟨p⟩
  rw [← full_weight G he]
  calc
    v y ≤ ((G.adj ^ n) x y : ℝ) * v y := le_mul_of_one_le_left (hv y).le one
    _ ≤ _ := Finset.single_le_sum (fun z _ => mul_nonneg (Nat.cast_nonneg _) (hv z).le)
      (Finset.mem_univ y)

/-- One named occurrence suffices, even among parallel equally labelled edges. -/
theorem missed_weight {s : ℝ} {v : V → ℝ} (hv : ∀ x, 0 < v x)
    (he : R[G.adj] *ᵥ v = s • v) {k : ℕ} (wrd : Word A ⟨k⟩)
    {x y : V} {n : ℕ} (p : G.Walk x y n)
    (hit : List.IsInfix (List.ofFn wrd) (List.ofFn (read G label p))) :
    avoidingWeight G label wrd n v x + v y ≤ s ^ n * v x := by
  classical
  have weak (z : V) : avoidingCount G label wrd n x z ≤ (G.adj ^ n) x z := by
    rw [P2A.Walks.pow_apply]
    exact Finset.card_le_univ _
  have strict : avoidingCount G label wrd n x y < (G.adj ^ n) x y := by
    rw [P2A.Walks.pow_apply]
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun sub => ?_⟩
    exact (Finset.mem_filter.mp (sub (Finset.mem_univ p))).2 hit
  rw [← full_weight G he]
  calc
    _ = ∑ z, ((avoidingCount G label wrd n x z : ℝ) * v z +
          if y = z then v z else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ y)]
      rfl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases h : y = z
      · subst z
        rw [if_pos rfl, ← add_one_mul, ← Nat.cast_one, ← Nat.cast_add]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt strict)) (hv y).le
      · rw [if_neg h, add_zero]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (weak z)) (hv z).le

/-- Loss on a common positive block. A path back from each missing walk's end
controls the ratio of endpoint weights. Taking a finite minimum makes the loss
uniform even over all positive right eigenpairs. -/
theorem uniform_avoidance [DecidableEq A] (hc : G.cyclic Set.univ) {k : ℕ}
    (wrd : Word A ⟨k⟩) (hk : 0 < k) (hw : wrd ∈ language G label k) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (s : ℝ) (v : V → ℝ), 0 < s → (∀ x, 0 < v x) → R[G.adj] *ᵥ v = s • v →
        ∀ x, avoidingWeight G label wrd L v x ≤ (1 - δ) * s ^ L * v x := by
  obtain ⟨L, hL, hits⟩ := common_hit G label hc wrd hk hw
  choose y p hit using hits
  have back (x : V) : ∃ m, Nonempty (G.Walk (y x) x m) :=
    P2A.PeriodSupport.same_scc G hc.1 (Set.mem_univ _) (Set.mem_univ _)
  choose m hm using back
  letI : Nonempty V := ⟨hc.2.choose⟩
  let B := max 1 (spectralRadius ℂ ((Nat.castRingHom ℂ).mapMatrix G.adj)).toReal
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let d (x : V) := (1 + B ^ (L + m x))⁻¹
  have hden (x : V) : 1 < 1 + B ^ (L + m x) := lt_add_of_pos_right _ (pow_pos hB _)
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨L, hL, d i, inv_pos.mpr (zero_lt_one.trans (hden i)),
    inv_lt_one_of_one_lt₀ (hden i), ?_⟩
  intro s v hs hv he x
  have bound : s ≤ B := by
    refine le_trans (P2A.Positive.growth_bound G.adj v hv s hs.le ?_) (le_max_right _ _)
    intro j
    rw [he]
    exact le_rfl
  obtain ⟨q⟩ := hm x
  have loss : d x * (s ^ L * v x) ≤ v (y x) := by
    apply (inv_mul_le_iff₀ (zero_lt_one.trans (hden x))).mpr
    calc
      _ ≤ s ^ L * (s ^ m x * v (y x)) :=
        mul_le_mul_of_nonneg_left (weight_along G hv he q) (pow_pos hs _).le
      _ = s ^ (L + m x) * v (y x) := by rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ hs.le bound _).trans (le_add_of_nonneg_left zero_le_one)) (hv _).le
  have uniform : d i * (s ^ L * v x) ≤ v (y x) :=
    (mul_le_mul_of_nonneg_right (hi x (Finset.mem_univ x))
      (mul_pos (pow_pos hs _) (hv _)).le).trans loss
  rw [mul_assoc, sub_mul, one_mul]
  exact le_sub_iff_add_le.mpr ((add_le_add_left uniform _).trans
    (missed_weight G label hv he wrd (p x) (hit x)))

end P2A.AvoidanceBlock
