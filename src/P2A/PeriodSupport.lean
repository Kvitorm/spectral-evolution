import P2A.Walks
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Eventual support of traces of powers of finite directed multigraphs. -/
namespace P2A.PeriodSupport
open P2A.Core P2A.Walks Filter

/-- An additive family of lengths eventually contains exactly the multiples of its gcd.
Zero need not be in the family. The empty family is allowed. -/
theorem saturation (s : Set ℕ) (add : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ s ↔ Nat.setGcd s ∣ n := by
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge s
  refine ⟨max 1 N, fun n hn => ⟨Nat.setGcd_dvd_of_mem, fun hd => ?_⟩⟩
  let T : AddSubmonoid ℕ :=
    { carrier := {m | m = 0 ∨ m ∈ s}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro a b (rfl | ha) (rfl | hb)
        · exact Or.inl rfl
        · exact Or.inr (by simpa using hb)
        · exact Or.inr (by simpa using ha)
        · exact Or.inr (add a ha b hb) }
  have sub : AddSubmonoid.closure s ≤ T :=
    AddSubmonoid.closure_le.mpr fun _ h => Or.inr h
  have h : n = 0 ∨ n ∈ s := sub (hN n (le_of_max_le_right hn) hd)
  exact h.resolve_left (by omega)

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  (G : Graph V E) {x y z : V} {C : Set V} {a b n : ℕ}

/-- Concatenate the actual named edges, retaining both endpoints. -/
noncomputable def append (p : G.Walk x y a) (q : G.Walk y z b) : G.Walk x z (a + b) := by
  induction p with
  | nil => rw [zero_add]; exact q
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih q)

theorem reach_trans (h : G.reach x y) (k : G.reach y z) : G.reach x z := by
  obtain ⟨i, ⟨p⟩⟩ := h
  obtain ⟨j, ⟨q⟩⟩ := k
  exact ⟨i + j, ⟨append G p q⟩⟩

theorem same_scc (hC : G.isSCC C) (hx : x ∈ C) (hy : y ∈ C) : G.reach x y := by
  obtain ⟨r, rfl⟩ := hC
  exact reach_trans G hx.2 hy.1

/-- Every cut of a closed walk based in a component still lies in the component. -/
theorem cut_mem (hC : G.isSCC C) (hx : x ∈ C)
    (p : G.Walk x y a) (q : G.Walk y x b) : y ∈ C := by
  obtain ⟨r, rfl⟩ := hC
  exact ⟨reach_trans G hx.1 ⟨a, ⟨p⟩⟩, reach_trans G ⟨b, ⟨q⟩⟩ hx.2⟩

/-- Only positive lengths enter the gcd. -/
def returns (x : V) : Set ℕ := {n | 0 < n ∧ Nonempty (G.Walk x x n)}

noncomputable def vertexPeriod (x : V) : ℕ := Nat.setGcd (returns G x)

/-- Gcd over all positive closed lengths with a marked start in C. -/
noncomputable def period (C : Set V) : ℕ :=
  Nat.setGcd {n | ∃ x ∈ C, n ∈ returns G x}

theorem returns_add (h : a ∈ returns G x) (k : b ∈ returns G x) :
    a + b ∈ returns G x := by
  obtain ⟨ha, ⟨p⟩⟩ := h
  obtain ⟨hb, ⟨q⟩⟩ := k
  exact ⟨Nat.add_pos_left ha _, ⟨append G p q⟩⟩

theorem vertex_saturation (x : V) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ returns G x ↔ vertexPeriod G x ∣ n :=
  saturation _ fun _ h _ k => returns_add G h k

theorem vertexPeriod_dvd (p : G.Walk x x n) : vertexPeriod G x ∣ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn]; exact dvd_zero _
  · exact Nat.setGcd_dvd_of_mem (s := returns G x) ⟨hn, ⟨p⟩⟩

/-- Compare going to y and back with inserting an arbitrary return at y. -/
theorem transport_dvd (h : G.reach x y) (k : G.reach y x) (w : G.Walk y y n) :
    vertexPeriod G x ∣ n := by
  obtain ⟨i, ⟨p⟩⟩ := h
  obtain ⟨j, ⟨q⟩⟩ := k
  apply (Nat.dvd_add_right (vertexPeriod_dvd G (append G p q))).mp
  rw [Nat.add_right_comm]
  exact vertexPeriod_dvd G (append G (append G p w) q)

theorem transport_eq (h : G.reach x y) (k : G.reach y x) :
    vertexPeriod G x = vertexPeriod G y := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_setGcd_iff.mpr
    rintro m ⟨_, ⟨w⟩⟩
    exact transport_dvd G h k w
  · apply Nat.dvd_setGcd_iff.mpr
    rintro m ⟨_, ⟨w⟩⟩
    exact transport_dvd G k h w

theorem period_dvd (hx : x ∈ C) (hn : n ∈ returns G x) : period G C ∣ n :=
  Nat.setGcd_dvd_of_mem (s := {k | ∃ y ∈ C, k ∈ returns G y}) ⟨x, hx, hn⟩

theorem period_pos (hc : G.cyclic C) : 0 < period G C := by
  obtain ⟨_, x, hx, n, hw⟩ := hc
  exact Nat.pos_of_dvd_of_pos (period_dvd G hx (n := n+1) ⟨Nat.succ_pos n, hw⟩)
    (Nat.succ_pos n)

/-- Computing the gcd at any one vertex gives the full component period. -/
theorem period_eq (hC : G.isSCC C) (hx : x ∈ C) : period G C = vertexPeriod G x := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_setGcd_iff.mpr fun _ h => period_dvd G hx h
  · apply Nat.dvd_setGcd_iff.mpr
    rintro m ⟨y, hy, hm⟩
    rw [transport_eq G (same_scc G hC hx hy) (same_scc G hC hy hx)]
    exact Nat.setGcd_dvd_of_mem hm

/-- A single bound for all vertices, including graphs with no vertices. -/
theorem uniform_saturation :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x, n ∈ returns G x ↔ vertexPeriod G x ∣ n := by
  choose f hf using vertex_saturation G
  refine ⟨Finset.univ.sup f, fun n hn x => hf x n ?_⟩
  exact (Finset.le_sup (f := f) (Finset.mem_univ x)).trans hn

variable [DecidableEq V]
attribute [local instance] P2A.Walks.walkEnum

/-- Positivity is equivalent to existence of a named closed walk, also at zero. -/
theorem trace_pos_iff (n : ℕ) :
    0 < Matrix.trace (G.adj ^ n) ↔ ∃ x, Nonempty (G.Walk x x n) := by
  rw [trace_pow, Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨x, p⟩⟩
    exact ⟨x, ⟨p⟩⟩
  · rintro ⟨x, ⟨p⟩⟩
    exact ⟨⟨x, p⟩⟩

/-- Necessity holds at every positive length. -/
theorem support_of_pos (hn : 0 < n) (ht : 0 < Matrix.trace (G.adj ^ n)) :
    ∃ C, G.cyclic C ∧ period G C ∣ n := by
  obtain ⟨x, hw⟩ := (trace_pos_iff G n).mp ht
  have h : G.reach x x := ⟨0, ⟨.nil x⟩⟩
  have hx : x ∈ G.component x := ⟨h, h⟩
  refine ⟨G.component x, ⟨⟨x, rfl⟩, x, hx, ?_⟩, period_dvd G hx ⟨hn, hw⟩⟩
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ m => exact ⟨m, hw⟩

/-- Beyond one threshold the support is the union of the sets of multiples. -/
theorem period_support :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      0 < Matrix.trace (G.adj ^ n) ↔ ∃ C, G.cyclic C ∧ period G C ∣ n := by
  obtain ⟨N, hN⟩ := uniform_saturation G
  refine ⟨max 1 N, by omega, fun n hn =>
    ⟨support_of_pos G (by omega), ?_⟩⟩
  rintro ⟨C, ⟨hC, x, hx, _⟩, hd⟩
  rw [period_eq G hC hx] at hd
  have h := (hN n (le_of_max_le_right hn) x).mpr hd
  exact (trace_pos_iff G n).mpr ⟨x, h.2⟩

theorem eventually_trace_pos_iff :
    ∀ᶠ n : ℕ in atTop, 0 < Matrix.trace (G.adj ^ n) ↔
      ∃ C, G.cyclic C ∧ period G C ∣ n := by
  obtain ⟨N, _, h⟩ := period_support G
  exact eventually_atTop.mpr ⟨N, h⟩

theorem trace_zero_of_acyclic (h : ∀ C, ¬ G.cyclic C) (hn : 0 < n) :
    Matrix.trace (G.adj ^ n) = 0 := by
  by_contra ne
  obtain ⟨C, hc, _⟩ := support_of_pos G hn (Nat.pos_of_ne_zero ne)
  exact h C hc

theorem trace_zero_of_empty [IsEmpty V] (n : ℕ) :
    Matrix.trace (G.adj ^ n) = 0 := by
  by_contra ne
  obtain ⟨x, _⟩ := (trace_pos_iff G n).mp (Nat.pos_of_ne_zero ne)
  exact isEmptyElim x

end P2A.PeriodSupport
