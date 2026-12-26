import P2A.InputLabels
import P2A.InternalWalks

/-! Two-sided named paths. Scan time increases in the direction of edges,
and the spatial coordinate is its negative. Both tracks use this same origin. -/
namespace P2A.TwoSidedLabels
open P2A.Core P2A.Walks

universe u v w
variable {V : Type u} {E : Type v} {A : Type w} [Fintype V] [Fintype E]
  (G : Graph V E) (label : E → A)

/-- The edge at scan time k goes to the source of the edge at k+1. -/
abbrev BiPath := {p : ℤ → E // ∀ k, G.dst (p k) = G.src (p (k+1))}

def spatial (p : BiPath G) : Line A := fun i => label (p.val (-i))

def presented : Set (Line A) := Set.range (spatial G label)

def block (z : Line A) (a : ℤ) (n : ℕ) : Word A ⟨n⟩ := fun j => z (a + j.val)

def blocks (n : ℕ) : Set (Word A ⟨n⟩) :=
  {b | ∃ z ∈ presented G label, ∃ a : ℤ, block z a n = b}

theorem translate {z : Line A} (hz : z ∈ presented G label) (a : ℤ) :
    (fun i => z (i + a)) ∈ presented G label := by
  obtain ⟨p, rfl⟩ := hz
  refine ⟨⟨fun k => p.val (k-a), ?_⟩, ?_⟩
  · intro k
    rw [p.property, show k - a + 1 = k + 1 - a by omega]
  · funext i
    change label (p.val (-i-a)) = label (p.val (-(i+a)))
    rw [show -i-a = -(i+a) by omega]

variable {x y z : V} {n m : ℕ}

theorem read_names (q : G.Walk x y n) (i : Fin n) :
    LabelCounts.read G label q i = label (LabelCounts.read G id q i) := by
  induction q with
  | nil => exact Fin.elim0 i
  | cons e q ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa only [LabelCounts.read, Fin.cons_succ] using ih j

/-- Extraction preserves both endpoints and all names, independent of labels. -/
theorem segment (p : BiPath G) (s : ℤ) (n : ℕ) :
    ∃ q : G.Walk (G.src (p.val s)) (G.src (p.val (s+n))) n,
      ∀ i : Fin n, LabelCounts.read G id q i = p.val (s+i.val) := by
  induction n generalizing s with
  | zero =>
    rw [show s + ((0 : ℕ) : ℤ) = s by omega]
    exact ⟨.nil _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    have h := ih (s+1)
    rw [← p.property s] at h
    obtain ⟨q, hq⟩ := h
    rw [show s + ((n+1 : ℕ) : ℤ) = s+1+n by omega]
    refine ⟨.cons (p.val s) q, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp only [LabelCounts.read, Fin.cons_zero, id_eq, Fin.val_zero, Nat.cast_zero, add_zero]
    | succ j =>
      simp only [LabelCounts.read, Fin.cons_succ, hq, Fin.val_succ]
      exact congrArg p.val (show s+1+j.val = s + ((j.val+1 : ℕ) : ℤ) by omega)

/-- A single named walk works simultaneously for all label maps. -/
theorem window (p : BiPath G) (a : ℤ) (n : ℕ) :
    ∃ x y, ∃ q : G.Walk x y n, ∀ l : E → A,
      block (spatial G l p) a n = reverseWord (LabelCounts.read G l q) := by
  obtain ⟨q, hq⟩ := segment G p (1 - a - n) n
  refine ⟨_, _, q, ?_⟩
  intro l
  funext i
  change l (p.val (-(a + i.val))) = LabelCounts.read G l q i.rev
  rw [read_names, hq]
  have hi : i.val < n := i.isLt
  have hr : i.rev.val = n - (i.val + 1) := rfl
  exact congrArg (fun k : ℤ => l (p.val k))
    (show -(a + (i.val : ℤ)) = 1 - a - (n : ℤ) + i.rev.val by omega)

/-- Endpoint and consecutive-edge laws for the sequence of names of a walk. -/
theorem chain (q : G.Walk x y n) :
    (∀ i : Fin n, i.val = 0 → G.src (LabelCounts.read G id q i) = x) ∧
    (∀ i : Fin n, i.val + 1 = n → G.dst (LabelCounts.read G id q i) = y) ∧
    (∀ i j : Fin n, i.val + 1 = j.val →
      G.dst (LabelCounts.read G id q i) = G.src (LabelCounts.read G id q j)) := by
  induction q with
  | nil => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | @cons y n e q ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro i h
      have : i = 0 := Fin.ext h
      subst i
      rfl
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro h
        have hn : n = 0 := by simp only [Fin.val_zero] at h; omega
        subst n
        exact (zeroEquiv G (G.dst e) y q).property
      | succ i =>
        simp only [LabelCounts.read, Fin.cons_succ, Fin.val_succ]
        intro h
        exact ih.2.1 i (by omega)
    · intro i j
      cases j using Fin.cases with
      | zero => simp
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          simp only [LabelCounts.read, Fin.cons_zero, id_eq, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
          intro h
          exact (ih.1 j (by omega)).symm
        | succ i =>
          simp only [LabelCounts.read, Fin.cons_succ, Fin.val_succ]
          intro h
          exact ih.2.2 i j (by omega)

/-- Append a positive connector, retaining the original named prefix and
the vertex at the join. The length m+n reduces on the prefix by recursion. -/
theorem close_prefix (q : G.Walk x y n) (r : G.Walk y z m) (hm : 0 < m) :
    ∃ c : G.Walk x z (m+n),
      G.src (LabelCounts.read G id c ⟨n, by change n < m+n; omega⟩) = y ∧
      ∀ i : Fin n, LabelCounts.read G id c ⟨i.val, by change i.val < m+n; omega⟩ =
        LabelCounts.read G id q i := by
  induction q with
  | nil => exact ⟨r, (chain G r).1 ⟨0, hm⟩ rfl, fun i => Fin.elim0 i⟩
  | @cons y n e q ih =>
    obtain ⟨c, hj, hc⟩ := ih r
    refine ⟨.cons e c, ?_, ?_⟩
    · change G.src (LabelCounts.read G id (.cons e c)
        (Fin.succ (⟨n, by omega⟩ : Fin (m+n)))) = y
      simp only [LabelCounts.read, Fin.cons_succ]
      exact hj
    · intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change LabelCounts.read G id (.cons e c)
          (Fin.succ (⟨j.val, by omega⟩ : Fin (m+n))) =
          LabelCounts.read G id (.cons e q) j.succ
        simp only [LabelCounts.read, Fin.cons_succ]
        exact hc j

/-- Euclidean residue, also for negative scan times. -/
def phase (hn : 0 < n) (k : ℤ) : Fin n :=
  ⟨(k % (n : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos k (show 0 < (n : ℤ) by omega)
    omega⟩

theorem phase_nat (hn : 0 < n) (j : ℕ) (hj : j < n) :
    phase hn j = ⟨j, hj⟩ := by
  apply Fin.ext
  simp only [phase, Int.emod_eq_of_lt (show (0 : ℤ) ≤ j by omega)
    (show (j : ℤ) < n by omega), Int.toNat_natCast]

theorem phase_next (hn : 0 < n) (k : ℤ) :
    (phase hn k).val + 1 = (phase hn (k+1)).val ∨
    ((phase hn k).val + 1 = n ∧ (phase hn (k+1)).val = 0) := by
  have hlo := Int.emod_nonneg k (show (n : ℤ) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos k (show 0 < (n : ℤ) by omega)
  simp only [phase]
  rw [← Int.emod_add_emod k (n : ℤ) 1]
  by_cases h : k % (n : ℤ) + 1 < n
  · left
    rw [Int.emod_eq_of_lt (by omega) h]
    omega
  · right
    rw [show k % (n : ℤ) + 1 = n by omega, Int.emod_self]
    omega

/-- Repetition of an actual closed walk with the cut at its start. -/
def periodic (c : G.Walk x x n) (hn : 0 < n) : BiPath G :=
  ⟨fun k => LabelCounts.read G id c (phase hn k), by
    intro k
    obtain ⟨h₀, h₁, h₂⟩ := chain G c
    rcases phase_next hn k with h | ⟨h, h'⟩
    · exact h₂ _ _ h
    · exact (h₁ _ h).trans (h₀ _ h').symm⟩

theorem periodic_add (c : G.Walk x x n) (hn : 0 < n) (k : ℤ) :
    (periodic G c hn).val (k+n) = (periodic G c hn).val k := by
  simp only [periodic, phase, Int.add_emod_right]

section Components
variable [DecidableEq V] {D : Set V} [DecidablePred (· ∈ D)]
local notation "H" => (Graph.induced G D)

/-- Every internal walk, even the empty one, embeds as a marked segment of a
periodic internal path. The witness period need not be least. -/
theorem extend (hD : G.cyclic D) {x y : D} (q : (H).Walk x y n) :
    ∃ p : BiPath H, (∃ L : ℕ, 0 < L ∧ ∀ k : ℤ, p.val (k+L) = p.val k) ∧
      (H).src (p.val 0) = x ∧ (H).src (p.val n) = y ∧
      ∀ i : Fin n, p.val i.val = LabelCounts.read H id q i := by
  obtain ⟨m, hm, h⟩ := InternalWalks.cyclic_positive G hD y x
  obtain ⟨r⟩ := (InternalWalks.pow_pos_iff H y x m).mp h
  obtain ⟨c, hj, hc⟩ := close_prefix H q r hm
  have hp : 0 < m+n := by omega
  refine ⟨periodic H c hp, ⟨m+n, hp, periodic_add H c hp⟩, ?_, ?_, ?_⟩
  · apply (chain H c).1 (phase hp 0)
    simp [phase]
  · change (H).src (LabelCounts.read H id c (phase hp n)) = y
    rw [phase_nat hp n (by omega)]
    exact hj
  · intro i
    change LabelCounts.read H id c (phase hp i.val) = _
    rw [phase_nat hp i.val (by omega)]
    exact hc i

theorem walk_window (hD : G.cyclic D) (l : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} → A)
    {x y : D} (q : (H).Walk x y n) :
    ∃ p : BiPath H,
      block (spatial H l p) (1 - n) n = reverseWord (LabelCounts.read H l q) := by
  obtain ⟨p, _, _, _, he⟩ := extend G hD q
  refine ⟨p, ?_⟩
  funext i
  change l (p.val (-(1 - (n : ℤ) + i.val))) = LabelCounts.read H l q i.rev
  rw [read_names, ← he]
  have hi : i.val < n := i.isLt
  have hr : i.rev.val = n - (i.val + 1) := rfl
  exact congrArg (fun k : ℤ => l (p.val k))
    (show -(1 - (n : ℤ) + i.val) = (i.rev.val : ℤ) by omega)

theorem presented_nonempty (hD : G.cyclic D)
    (l : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} → A) :
    (presented H l).Nonempty := by
  obtain ⟨x⟩ := (InternalWalks.cyclic_inputs G hD).1
  obtain ⟨p, _⟩ := extend G hD (Graph.Walk.nil x)
  exact ⟨spatial H l p, p, rfl⟩

variable [DecidableEq A]

/-- Exactly the reversed finite language. The set on the left takes windows
of two-sided paths over all integer origins. -/
theorem blocks_eq (hD : G.cyclic D) (l : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} → A)
    (n : ℕ) :
    blocks H l n = ↑((LabelCounts.language H l n).image reverseWord) := by
  ext b
  change _ ↔ b ∈ (LabelCounts.language H l n).image reverseWord
  rw [Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, a, rfl⟩
    obtain ⟨x, y, q, hq⟩ := window (A := A) H p a n
    exact ⟨LabelCounts.read H l q,
      (LabelCounts.mem_language H l _).mpr ⟨⟨x, y, q⟩, rfl⟩, (hq l).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨⟨x, y, q⟩, rfl⟩ := (LabelCounts.mem_language H l w).mp hw
    obtain ⟨p, hp⟩ := walk_window G hD l q
    exact ⟨spatial H l p, ⟨p, rfl⟩, 1 - n, hp⟩

theorem block_count (hD : G.cyclic D) (l : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} → A)
    (n : ℕ) : Nat.card (blocks H l n) = LabelCounts.count H l n := by
  rw [blocks_eq G hD l]
  change Nat.card ↥((LabelCounts.language H l n).image reverseWord) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact LabelCounts.spatial_count H l n

end Components

section Pair
variable [Fintype A] (f : Rule A) (t : Depth) (ht : 0 < t.val)
  [DecidableEq (f.Boundary t)] (D : Set (Pair (f.Boundary t))) [DecidablePred (· ∈ D)]
local notation "J" => (Graph.induced (Iterate.Q f t ht) D)
local notation "ins" => (fun e => InputLabels.input f t ht (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f t ht) (Subtype.val e))

/-- Both label lines come from the very same path, with a shared spatial cut. -/
theorem path_forward (p : BiPath J) :
    f.lineAt t (spatial J ins p) = spatial J outs p := by
  funext a
  obtain ⟨x, y, q, hw⟩ := window (A := A) J p a (f.span * t.val + 1)
  have h := InputLabels.line_window f t ht D q (spatial J ins p) a
    (fun j => congrFun (hw ins) j) 0 (by simp)
  have ho := congrFun (hw outs) 0
  simpa only [block, Fin.val_zero, Nat.cast_zero, add_zero] using (ho.trans h).symm

/-- Full image equality, with no assumption about extensions of arbitrary words. -/
theorem image_eq :
    (f.lineAt t) '' presented J ins = presented J outs := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, (path_forward f t ht D p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨spatial J ins p, ⟨p, rfl⟩, path_forward f t ht D p⟩

end Pair

/-- The depth-one identity F(U) = Y for the literal pair graph. -/
theorem one_step [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
    (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] :
    f.onLine '' presented ((Iterate.Q f ⟨1⟩ one_pos).induced D)
      (fun e => InputLabels.input f ⟨1⟩ one_pos e.val) =
    presented ((Iterate.Q f ⟨1⟩ one_pos).induced D)
      (fun e => (Iterate.scan f ⟨1⟩ one_pos).label e.val) := by
  simpa only [Rule.lineAt, Function.iterate_one] using image_eq f ⟨1⟩ one_pos D

end P2A.TwoSidedLabels
