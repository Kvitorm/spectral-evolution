import P2A.GapPacking

namespace P2A.GapLaw
open scoped Classical

variable (R : ℕ → ℕ → ℕ → Prop) (T : ℕ)

/-- Positive endpoint gaps available somewhere up to depth T. -/
noncomputable def gaps : Finset ℕ :=
  (Finset.range T).filter (fun g => 1 ≤ g ∧ R (g+1) 1 (g+1))

theorem mem_gap (g : ℕ) :
    g ∈ gaps R T ↔ g < T ∧ 1 ≤ g ∧ R (g+1) 1 (g+1) := by
  simp [gaps]

variable (norm : ∀ t i j : ℕ, 1 ≤ i → i < j → j ≤ t → t ≤ T →
    (R t i j ↔ R (j-i+1) 1 (j-i+1)))
  (comp : ∀ t i j k : ℕ, 1 ≤ i → i < j → j < k → k ≤ t → t ≤ T →
    R t i j → R t j k → R t i k)

include norm in
theorem link {t i j : ℕ} (hi : 1 ≤ i) (ij : i < j) (hj : j ≤ t) (fit : t ≤ T) :
    R t i j ↔ j-i ∈ gaps R T := by
  rw [mem_gap, norm t i j hi ij hj fit]
  exact ⟨fun h => ⟨by omega, by omega, h⟩, fun h => h.2.2⟩

include norm comp in
theorem closed : ∀ a ∈ gaps R T, ∀ b ∈ gaps R T, a+b < T → a+b ∈ gaps R T := by
  intro a ha b hb fit
  have pa := ((mem_gap R T a).mp ha).2.1
  have pb := ((mem_gap R T b).mp hb).2.1
  have step := link R T norm (t := a+b+1) (i := a+1) (j := a+b+1)
    (by omega) (by omega) le_rfl (by omega)
  rw [show a+b+1-(a+1) = b by omega] at step
  have first := link R T norm (t := a+b+1) (i := 1) (j := a+1)
    le_rfl (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at first
  exact (mem_gap R T _).mpr ⟨fit, by omega, comp (a+b+1) 1 (a+1) (a+b+1)
    le_rfl (by omega) (by omega) le_rfl (by omega) (first.mpr ha) (step.mpr hb)⟩

include norm comp in
theorem sharp {t : ℕ} (ht : 1 ≤ t) (fit : t ≤ T) :
    (∀ xs : List ℕ, (∀ i ∈ xs, 1 ≤ i ∧ i ≤ t) →
      xs.Pairwise (fun i j => i < j ∧ R t i j) →
      xs.length ≤ (if h : (gaps R T).Nonempty then 1 + (t-1)/(gaps R T).min' h else 1)) ∧
    ∃ xs : List ℕ, xs ≠ [] ∧ (∀ i ∈ xs, 1 ≤ i ∧ i ≤ t) ∧
      xs.Pairwise (fun i j => i < j ∧ R t i j) ∧
      xs.length = (if h : (gaps R T).Nonempty then 1 + (t-1)/(gaps R T).min' h else 1) := by
  have allowed : ∀ g ∈ gaps R T, 1 ≤ g ∧ g < T := by
    intro g hg
    obtain ⟨lt, pos, _⟩ := (mem_gap R T g).mp hg
    exact ⟨pos, lt⟩
  obtain ⟨upper, xs, hx, len⟩ := GapPacking.sharp allowed ht fit
  constructor
  · intro ys valid pairs
    by_cases e : ys = []
    · subst ys
      exact Nat.zero_le _
    apply upper
    refine ⟨e, valid, ?_⟩
    have pw : ys.Pairwise (fun i j => i < j ∧ j-i ∈ gaps R T) := by
      apply pairs.imp_of_mem
      intro i j hi hj p
      exact ⟨p.1, (link R T norm (valid i hi).1 p.1 (valid j hj).2 fit).mp p.2⟩
    exact pw.isChain
  · refine ⟨xs, hx.1, hx.2.1, ?_, len⟩
    apply (GapPacking.pairwise fit (closed R T norm comp) hx).imp_of_mem
    intro i j hi hj p
    exact ⟨p.1, (link R T norm (hx.2.1 i hi).1 p.1 (hx.2.1 j hj).2 fit).mpr p.2⟩

end P2A.GapLaw
