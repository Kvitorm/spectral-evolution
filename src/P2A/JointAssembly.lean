import P2A.RingReturnLower
import P2A.AvoidanceUpper
import P2A.PowerCClosure
import P2A.Deficit

open P2A.Core P2A.JointTransfer P2A.BinTransfer
open P2A.CriticalSequence (R)
open P2A.RingTrace (collisionSeq)
open P2A.AvoidanceUpper (Avoid)
open P2A.RingReturnLower (Returns)
open Filter Asymptotics
open scoped Classical

universe u

namespace P2A.JointAssembly

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) {T : ℕ}

/-- The range is empty at horizon one. Negation supplies equality of whole shifts. -/
theorem not_avoid_iff (T : ℕ) :
    ¬ Avoid f T ↔ ∃ j : ℕ, j + 2 ≤ T ∧
      ∃ D E : Set (Pair (f.Boundary ⟨1⟩)), Returns f D E j := by
  constructor
  · intro h
    by_contra none
    apply h
    intro j hj D E hD hE eq
    exact none ⟨j, hj, D, E, hD, hE, eq⟩
  · rintro ⟨j,hj,D,E,hD,hE,eq⟩ avoid
    exact avoid j hj D E hD hE eq

/-- The natural-index family uses the original ring on every positive width. -/
theorem width_error (T : ℕ) (n : Width) :
    jError (ringFamily f) f.capacity T n.val =
      Fib.J (f.onRing n) f.capacity ⟨T⟩ - T * Fib.J (f.onRing n) f.capacity ⟨1⟩ := by
  have hw : (⟨max n.val 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩ : Width) = n := by
    rcases n with ⟨m,hm⟩
    congr 1
    exact max_eq_left hm
  exact congrArg (fun w : Width =>
    Fib.J (f.onRing w) f.capacity ⟨T⟩ - T * Fib.J (f.onRing w) f.capacity ⟨1⟩) hw

/-- The same width occurs in the period condition, exponential and signed error. -/
theorem signed_lower (fail : ¬ Avoid f T) :
    ∃ c : ℝ, ∃ p N : ℕ, 0 < c ∧ 0 < p ∧ ∀ n : ℕ, N ≤ n → p ∣ n →
      c * R f ^ n ≤ jError (ringFamily f) f.capacity T n := by
  obtain ⟨j,hj,D,E,h⟩ := (not_avoid_iff f T).mp fail
  obtain ⟨c,p,N,hc,hp,low⟩ := RingReturnLower.return_lower f D E j h T hj
  refine ⟨c,p,max N 1,hc,hp,?_⟩
  intro n hn hd
  let w : Width := ⟨n, (le_max_right N 1).trans hn⟩
  exact (low w ((le_max_left N 1).trans hn) hd).trans_eq (width_error f T w).symm

/-- A positive signed lower bound on a cofinal progression excludes full little-o. -/
theorem cofinal_obstruction {g : ℕ → ℝ} {ρ c : ℝ} {p N : ℕ}
    (pos : 0 < ρ) (hc : 0 < c) (hp : 0 < p)
    (low : ∀ n : ℕ, N ≤ n → p ∣ n → c * ρ ^ n ≤ g n) :
    ¬ (g =o[atTop] (fun n : ℕ => ρ ^ n)) := by
  intro small
  obtain ⟨M, upper⟩ := eventually_atTop.mp (small.def (half_pos hc))
  let n := p * (max N M + 1)
  have large : max N M ≤ n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hp)
  have h := upper n ((le_max_right N M).trans large)
  change ‖g n‖ ≤ c / 2 * ‖ρ ^ n‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos pos n)] at h
  have lower := low n ((le_max_left N M).trans large) (dvd_mul_right _ _)
  exact (not_lt_of_ge (lower.trans ((le_abs_self _).trans h)))
    (mul_lt_mul_of_pos_right (half_lt_self hc) (pow_pos pos n))

/-- Signed errors relative to depth one at the single horizon T. -/
def Joint (T : ℕ) : Prop :=
  ((fun n => (Fib.collisions (ringFamily f n) ⟨T⟩ : ℝ) -
      T * (Fib.collisions (ringFamily f n) ⟨1⟩ : ℝ)) =o[atTop] (fun n : ℕ => R f ^ n)) ∧
  ((fun n => (Fib.deficit (ringFamily f n) ⟨T⟩ : ℝ) -
      T * (Fib.deficit (ringFamily f n) ⟨1⟩ : ℝ)) =o[atTop] (fun n : ℕ => R f ^ n))

def SmallJ (T : ℕ) : Prop :=
  jError (ringFamily f) f.capacity T =o[atTop] (fun n : ℕ => R f ^ n)

theorem small_avoids (pos : 0 < R f) (small : SmallJ f T) : Avoid f T := by
  by_contra fail
  obtain ⟨c,p,N,hc,hp,low⟩ := signed_lower f fail
  exact cofinal_obstruction pos hc hp low small

/-- No abstract cap premise remains. -/
theorem joint_iff_small (pos : 0 < R f) (hT : 1 ≤ T) :
    Joint f T ↔ SmallJ f T :=
  ring_joint f (fun w => RingBoundary.hasCap f w) hT pos

/-- One base, coefficient and threshold for every depth and every centered bin. -/
def Bins (T : ℕ) : Prop :=
  ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∀ n ≥ N,
      |binError (ringFamily f) r a n| ≤ K * θ ^ n

theorem avoid_bins (pos : 0 < R f) (hT : 1 ≤ T) (h : Avoid f T) : Bins f T :=
  AvoidanceUpper.bins f T hT pos h

theorem cap (n : ℕ) : Fib.hasCap (ringFamily f n) f.capacity :=
  RingBoundary.hasCap f ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

theorem bin_rate (h : Bins f T) (r : ℕ) (hr : 1 ≤ r) (ht : r ≤ T) (a : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < R f ∧
      binError (ringFamily f) r a =O[atTop] (fun n : ℕ => θ ^ n) := by
  obtain ⟨θ,K,N,hθ,lt,_,all⟩ := h
  refine ⟨θ,hθ,lt,IsBigO.of_bound K ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hθ n)] using all r hr ht a n hn

/-- Even separate bin rates on the finite support suffice. Use the two loss
tests in the order G,C, then restore the order C,G of the joint criterion. -/
theorem finite_joint (pos : 0 < R f) (hT : 1 ≤ T)
    (each : ∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, a ≤ f.capacity ^ T →
      ∃ θ : ℝ, 0 < θ ∧ θ < R f ∧
        binError (ringFamily f) r a =O[atTop] (fun n : ℕ => θ ^ n)) :
    Joint f T := by
  obtain ⟨θ,hθ,lt,both⟩ := loss_bounds (ringFamily f) (cap f) T (R f) pos each
  obtain ⟨g,c⟩ := both T hT le_rfl
  exact ⟨PowerCClosure.smaller_isLittleO pos hθ lt c,
    PowerCClosure.smaller_isLittleO pos hθ lt g⟩

theorem bins_joint (pos : 0 < R f) (hT : 1 ≤ T) (h : Bins f T) : Joint f T :=
  finite_joint f pos hT (fun r hr ht a _ => bin_rate f h r hr ht a)

/-- Four equivalent conditions at fixed positive horizon and positive radius. -/
theorem joint (pos : 0 < R f) (hT : 1 ≤ T) :
    (Joint f T ↔ SmallJ f T) ∧ (SmallJ f T ↔ Avoid f T) ∧
    (Avoid f T ↔ Bins f T) ∧ (Bins f T ↔ Joint f T) := by
  have a := joint_iff_small f pos hT
  have b := small_avoids f (T := T) pos
  have c := avoid_bins f pos hT
  have d := bins_joint f pos hT
  exact ⟨a, ⟨b, fun h => a.mp (d (c h))⟩, ⟨c, fun h => b (a.mp (d h))⟩,
    ⟨d, fun h => c (b (a.mp h))⟩⟩

theorem depth_one (pos : 0 < R f) :
    Joint f 1 ∧ SmallJ f 1 ∧ Avoid f 1 ∧ Bins f 1 := by
  have avoid : Avoid f 1 := by
    intro j hj
    omega
  have h := joint f pos (T := 1) le_rfl
  have small := h.2.1.mpr avoid
  exact ⟨h.1.mpr small, small, avoid, h.2.2.1.mp avoid⟩

/-- Keep the original rate for all statistics. Only the coefficient depends on φ. -/
theorem statistics (h : Bins f T) :
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∀ n ≥ N,
        |binError (ringFamily f) r a n| ≤ K * θ ^ n) ∧
      ∀ φ : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r → r ≤ T →
        statError (ringFamily f) r φ =O[atTop] (fun n : ℕ => θ ^ n) := by
  obtain ⟨θ,K,N,hθ,lt,hK,all⟩ := h
  refine ⟨θ,K,N,hθ,lt,hK,all,?_⟩
  intro φ r hr ht
  refine IsBigO.of_bound ((∑ a ∈ Finset.range (f.capacity ^ T + 1), |φ a|) * K) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hθ n)] using
    stat_bound (ringFamily f) (cap f) (T := T) (K := K) (θ := θ)
      (fun j hj jt a _ => all j hj jt a) φ r hr ht n hn

/-- One threshold works even for the entire collection of fixed statistics:
the finite vector of bin errors is eventually identically zero. -/
theorem radius_one (one : R f = 1) (hT : 1 ≤ T) (h : Joint f T) :
    ∀ᶠ n in atTop, ∀ r : ℕ, 1 ≤ r → r ≤ T →
      (∀ a : ℕ, binError (ringFamily f) r a n = 0) ∧
      ∀ φ : ℕ → ℝ, statError (ringFamily f) r φ n = 0 := by
  have pos : 0 < R f := by rw [one]; exact zero_lt_one
  have bins := (joint f pos hT).2.2.2.mpr h
  have vanish := eventual_zero (ringFamily f) (cap f) hT (by
    intro r hr ht a
    have rate := bin_rate f bins r hr ht a
    rw [one] at rate
    exact rate)
  filter_upwards [vanish] with n hn
  intro r hr ht
  refine ⟨hn r hr ht, ?_⟩
  intro φ
  obtain ⟨hm,bound⟩ := horizon_cap (ringFamily f n) (cap f n) T
  unfold statError
  rw [expand_error _ φ _ T hm (fun j _ hj => bound j hj) r hr ht]
  refine Finset.sum_eq_zero fun a _ => ?_
  exact mul_eq_zero.mpr (Or.inr (hn r hr ht a))

/-- The collision sequence uses zero at index zero. The family uses width one
there. Only positive indices enter the eventual comparison. -/
theorem collision_pos (r n : ℕ) (hn : 0 < n) :
    collisionSeq f ⟨r⟩ n = Fib.collisions (ringFamily f n) ⟨r⟩ := by
  let w : Width := ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  have e : w.val = n := max_eq_left hn
  exact (congrArg (collisionSeq f ⟨r⟩) e.symm).trans
    (RingTrace.collisionSeq_width f ⟨r⟩ w)

variable {p k : ℕ}

/-- Signed sampled errors. Only the C comparison uses collisionSeq. -/
def Samples (p k T : ℕ) : Prop :=
  ((fun n : ℕ => (collisionSeq f ⟨T⟩ n : ℝ) - k * (collisionSeq f ⟨p⟩ n : ℝ))
    =o[atTop] (fun n : ℕ => R f ^ n)) ∧
  ((fun n : ℕ => Deficit.G (ringFamily f n) T - k * Deficit.G (ringFamily f n) p)
    =o[atTop] (fun n : ℕ => R f ^ n))

theorem sampled_joint (pos : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (eq : T = p * k)
    (both : Samples f p k T) : Joint f T := by
  have hT : 1 ≤ T := by rw [eq]; exact Nat.mul_pos hp (by omega)
  obtain ⟨θ,K,hθ,lt,_,fine⟩ := PowerCClosure.powerC f pos hp hk eq both.1
  have c := PowerCClosure.smaller_isLittleO pos hθ lt (fine T hT le_rfl).2
  refine ⟨?_, Deficit.powerG_signed_isLittleO (ringFamily f) hp hk eq
    (scale := fun n : ℕ => R f ^ n) (Eventually.of_forall (fun n => pow_pos pos n)) both.2 T hT le_rfl⟩
  refine c.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [collision_pos f T n hn, collision_pos f 1 n hn]

/-- PowerBins at T = pk, with a single smaller base for all bins and tests. -/
theorem powerBins (pos : 0 < R f) (hp : 1 ≤ p) (hk : 2 ≤ k) (eq : T = p * k)
    (both : Samples f p k T) :
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∀ n ≥ N,
        |binError (ringFamily f) r a n| ≤ K * θ ^ n) ∧
      ∀ φ : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r → r ≤ T →
        statError (ringFamily f) r φ =O[atTop] (fun n : ℕ => θ ^ n) := by
  have hT : 1 ≤ T := by rw [eq]; exact Nat.mul_pos hp (by omega)
  exact statistics f ((joint f pos hT).2.2.2.mpr (sampled_joint f pos hp hk eq both))

end P2A.JointAssembly
