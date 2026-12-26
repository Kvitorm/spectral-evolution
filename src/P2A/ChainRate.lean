import P2A.IntervalChains
import P2A.IntervalVisits
import P2A.ChainSplit
import P2A.SubadditiveRate

/-!
# Growth of the stack critical-chain maximum

The length counts distinct critical components, allowing reachability
through intermediate vertices. Depth zero is a separate convention.
-/

namespace P2A.ChainRate

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift
open Filter Topology
attribute [local instance] IntervalCritical.keptEq

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)

local notation "R₁" => rho (Iterate.Q f ⟨1⟩ (by decide))

/-- Chain height on the actual stack pair graph at positive depth. -/
noncomputable def H (n : ℕ) : ℕ :=
  if n = 0 then 0 else LiftChains.maximum (machine f ⟨n⟩).pairGraph

theorem at_zero : H f 0 = 0 := by
  exact if_pos rfl

theorem at_pos (n : ℕ) (hn : 0 < n) :
    H f n = LiftChains.maximum (machine f ⟨n⟩).pairGraph :=
  if_neg hn.ne'

/-- Reconcile the vertex equality decisions used by the two interval APIs. -/
theorem change_decision {X E : Type*} [Fintype X] [Fintype E] {g : Graph X E}
    {a b : DecidableEq X} {k : ℕ}
    (eq : @LiftChains.maximum X E _ _ a g = k) :
    @LiftChains.maximum X E _ _ b g = k := by
  rw [Subsingleton.elim b a]
  exact eq

/-- Compute the restricted maximum at its own width. -/
theorem interval_max (hp : 0 < R₁) (d r : Depth) (i : ℕ)
    (fit : i + r.val ≤ d.val) (hr : 0 < r.val) :
    LiftChains.maximum (restricted f d r i fit) = H f r.val := by
  have pos : 0 < rho (machine f r).pairGraph :=
    (IntervalRadius.positive f d r i fit hr hp).2.1
  have eq := (IntervalVisits.interval_transfer f d r i fit hr pos).2.1
  rw [at_pos f r.val hr]
  exact change_decision eq

/-- Either side of a cut embeds in the ambient maximum. -/
theorem width_le (hp : 0 < R₁) (d r : Depth) (i : ℕ)
    (fit : i + r.val ≤ d.val) (hr : 0 < r.val) : H f r.val ≤ H f d.val := by
  have hd : 0 < d.val := by omega
  rw [← interval_max f hp d r i fit hr, at_pos f d.val hd]
  exact IntervalChains.restricted_le f d r i fit hr

/-- Bound a filtered list, keeping its ambient criticality and reach data. -/
theorem part_le (hp : 0 < R₁) (d r : Depth) (i : ℕ)
    (fit : i + r.val ≤ d.val) (hr : 0 < r.val)
    (cs : List (Set (Pair (Stack f d))))
    (part : (∀ C ∈ cs, Critical (machine f d).pairGraph C ∧ C ⊆ kept f d r i fit) ∧
      cs.Nodup ∧ cs.Pairwise (machine f d).pairGraph.reaches) :
    cs.length ≤ H f r.val := by
  have marks : IntervalChains.Retained f d r i fit cs.length := by
    refine ⟨cs, ⟨fun C hc => (part.1 C hc).1, part.2⟩, ?_, rfl⟩
    intro C hc
    obtain ⟨crit, sub⟩ := part.1 C hc
    exact (ChainSplit.meet_iff_subset f d r i fit crit.1).mpr sub
  obtain ⟨ds, chain, len⟩ :=
    (IntervalChains.retained_iff f d r i fit hr _).mp marks
  exact len.symm.le.trans ((LiftChains.le_maximum chain).trans
    (interval_max f hp d r i fit hr).le)

/-- The two interval lengths add exactly on a maximum chain. -/
theorem bounds (hp : 0 < R₁) (s t : ℕ) :
    max (H f s) (H f t) ≤ H f (s + t) ∧ H f (s + t) ≤ H f s + H f t := by
  by_cases zs : s = 0
  · simp [zs, at_zero]
  by_cases zt : t = 0
  · simp [zt, at_zero]
  have hs := Nat.pos_of_ne_zero zs
  have ht := Nat.pos_of_ne_zero zt
  let d : Depth := ⟨s + t⟩
  have left : 0 + s ≤ s + t := by omega
  constructor
  · exact max_le (width_le f hp d ⟨s⟩ 0 left hs)
      (width_le f hp d ⟨t⟩ s le_rfl ht)
  · obtain ⟨cs, chain, len⟩ := LiftChains.maximum_attained (machine f d).pairGraph
    obtain ⟨sum, first, last⟩ :=
      ChainSplit.split_chain f s t cs chain.1 chain.2.1 chain.2.2
    have lo := part_le f hp d ⟨s⟩ 0 left hs _ first
    have hi := part_le f hp d ⟨t⟩ s le_rfl ht _ last
    have total : _ = H f (s + t) := (sum.trans len).trans (at_pos f (s + t) (by omega)).symm
    exact total.symm.le.trans (Nat.add_le_add lo hi)

theorem monotone (hp : 0 < R₁) : Monotone (H f) :=
  SubadditiveRate.monotone_of_max (H f) (fun s t => (bounds f hp s t).1)

theorem linear (hp : 0 < R₁) (n : ℕ) : H f n ≤ n * H f 1 := by
  induction n with
  | zero => simp [at_zero]
  | succ n ih =>
    rw [Nat.succ_mul]
    exact (bounds f hp n 1).2.trans (Nat.add_le_add_right ih _)

/-- Real normalized chain height, with only positive indices in the infimum. -/
theorem rate (hp : 0 < R₁) :
    Tendsto (fun n : ℕ => (H f n : ℝ) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => (H f n : ℝ) / n) '' Set.Ici 1))) :=
  SubadditiveRate.tendsto_rate (H f) (at_zero f) (fun s t => (bounds f hp s t).2)

/-- Joint chain-height interface. No spectral block identification is used. -/
theorem chain_rate (hp : 0 < R₁) :
    H f 0 = 0 ∧
    (∀ n : ℕ, 0 < n → H f n = LiftChains.maximum (machine f ⟨n⟩).pairGraph) ∧
    (∀ s t : ℕ, max (H f s) (H f t) ≤ H f (s + t) ∧
      H f (s + t) ≤ H f s + H f t) ∧
    Monotone (H f) ∧
    (∀ n : ℕ, H f n ≤ n * H f 1) ∧
    Tendsto (fun n : ℕ => (H f n : ℝ) / n) atTop
      (𝓝 (sInf ((fun n : ℕ => (H f n : ℝ) / n) '' Set.Ici 1))) :=
  ⟨at_zero f, at_pos f, bounds f hp, monotone f hp, linear f hp, rate f hp⟩

end P2A.ChainRate
