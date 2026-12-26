import P2A.SoficPresentation
import P2A.RecodedEntropy

/-!
# Entropy of a cyclic component of the one-step pair graph

The spatial languages use all integer offsets. The finite name counts use
free endpoints, so no restriction on lengths modulo the period is needed.
-/
namespace P2A.ComponentEntropy
open P2A.Core P2A.TwoSidedLabels P2A.RecodedEntropy Filter
open scoped Topology

universe u v w
variable {A : Type w}

section Presentation
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- The two spatial interfaces read the same sites, starting at the same offset. -/
theorem language_eq (l : E → A) (n : ℕ) :
    Collar.language n (presented G l) = blocks G l n := by
  ext b
  constructor
  · rintro ⟨z, hz, a, h⟩
    exact ⟨z, hz, a, h⟩
  · rintro ⟨z, hz, a, h⟩
    exact ⟨z, hz, a, h⟩

/-- For a cyclic component, reversal and extension of walks give the exact
distinct-name count. In particular, endpoints do not multiply this count. -/
theorem component_count [DecidableEq V] [DecidableEq A]
    {S : Set V} [DecidablePred (· ∈ S)] (hS : G.cyclic S)
    (l : {e : E // G.src e ∈ S ∧ G.dst e ∈ S} → A) (n : ℕ) :
    count (presented (G.induced S) l) n = LabelCounts.count (G.induced S) l n := by
  unfold count
  rw [language_eq]
  exact block_count G hS l n

end Presentation

/-- Every observed count is at least one. Thus the root limit is at least
one, and taking its logarithm requires no extra positivity hypothesis. -/
theorem rate_of_root [Fintype A] {X : Set (Line A)} (hne : X.Nonempty) {r : ℝ}
    (lim : Tendsto (fun n : ℕ => (count X n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 r)) :
    1 ≤ r ∧ Tendsto (rate X) atTop (𝓝 (Real.log r)) := by
  have lower : 1 ≤ r := by
    apply ge_of_tendsto lim
    filter_upwards with n
    have hc : 1 ≤ (count X n : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt (count_pos hne n))
    exact Real.one_le_rpow hc (div_nonneg zero_le_one (Nat.cast_nonneg n))
  refine ⟨lower, ?_⟩
  apply (lim.log (lt_of_lt_of_le zero_lt_one lower).ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n _
  have hp : 0 < (count X n : ℝ) := Nat.cast_pos.mpr (count_pos hne n)
  rw [Real.log_rpow hp, rate, one_div, div_eq_mul_inv, mul_comm]

variable [Fintype A] (f : Rule A) [DecidableEq (f.Boundary ⟨1⟩)]
  (D : Set (Pair (f.Boundary ⟨1⟩))) [DecidablePred (· ∈ D)] [DecidableEq A]
local notation "Q" => (Iterate.Q f ⟨1⟩ one_pos)
local notation "H" => (Graph.induced Q D)
local notation "ins" => (fun e => InputLabels.input f ⟨1⟩ one_pos (Subtype.val e))
local notation "outs" => (fun e => Machine.label (Iterate.scan f ⟨1⟩ one_pos) (Subtype.val e))
local notation "U" => (presented H ins)
local notation "Y" => (presented H outs)
local notation "ρ" => (ENNReal.toReal (spectralRadius ℂ
  (RingHom.mapMatrix (Nat.castRingHom ℂ) (Graph.adj H))))

/-- The first inserted letter and the common output letter are read on
the same internal edges. Each spatial count is positive, even at zero. -/
theorem counts (hD : Graph.cyclic Q D) (n : ℕ) :
    count U n = LabelCounts.count H ins n ∧
    count Y n = LabelCounts.count H outs n ∧
    0 < count U n ∧ 0 < count Y n :=
  ⟨component_count Q hD ins n, component_count Q hD outs n,
   count_pos (presented_nonempty Q hD ins) n,
   count_pos (presented_nonempty Q hD outs) n⟩

/-- Both shifts have the component entropy, as does every fixed forward
iterate of the output shift. The component need not be critical or aperiodic. -/
theorem entropy (hD : Graph.cyclic Q D) :
    1 ≤ ρ ∧ 0 < ρ ∧
    Tendsto (rate U) atTop (𝓝 (Real.log ρ)) ∧
    Tendsto (rate Y) atTop (𝓝 (Real.log ρ)) ∧
    ∀ j : ℕ, Tendsto (rate (f.lineAt ⟨j⟩ '' Y)) atTop (𝓝 (Real.log ρ)) := by
  have inRoot : Tendsto (fun n : ℕ => (count U n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 ρ) := by
    apply (InputLabels.internal_input_root f ⟨1⟩ one_pos D).congr'
    filter_upwards with n
    rw [(counts f D hD n).1]
  have outRoot : Tendsto (fun n : ℕ => (count Y n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 ρ) := by
    apply (LabelCounts.internal_output_root (Iterate.scan f ⟨1⟩ one_pos) D).congr'
    filter_upwards with n
    rw [(counts f D hD n).2.1]
  have outNe : (Y).Nonempty := presented_nonempty Q hD outs
  obtain ⟨lo, li⟩ := rate_of_root (presented_nonempty Q hD ins) inRoot
  have ly := (rate_of_root outNe outRoot).2
  exact ⟨lo, zero_lt_one.trans_le lo, li, ly, fun j => image_entropy f j outNe ly⟩

end P2A.ComponentEntropy

