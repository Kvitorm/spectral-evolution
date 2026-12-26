import P2A.DeficitPowers
import P2A.JointAssembly

open P2A.Core Filter Asymptotics
open P2A.CriticalSequence (R)
open P2A.JointTransfer (ringFamily)
open P2A.RingTrace (collisionSeq)
open P2A.RingGrowth (G)
open P2A.BinTransfer (binError statError)

universe u

namespace P2A.SampleReview

variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A) {p k T : ℕ}

/-- A single fixed sample, with signed errors on all widths. -/
def Both (p k : ℕ) : Prop :=
  ((fun n : ℕ => (collisionSeq f ⟨p*k⟩ n : ℝ) - k * (collisionSeq f ⟨p⟩ n : ℝ))
    =o[atTop] (fun n => R f ^ n)) ∧
  ((fun n : ℕ => G f ⟨p*k⟩ n - k * G f ⟨p⟩ n)
    =o[atTop] (fun n => R f ^ n))

theorem all_iff :
    DeficitPowers.Joint f ↔ ∀ r : ℕ, 1 ≤ r → Both f 1 r := by
  simp only [DeficitPowers.Joint, CollisionPowers.AllDepths, DeficitPowers.AllDepths,
    Both, one_mul]
  exact ⟨fun h r hr => ⟨h.1 r hr,h.2 r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩⟩

/-- Each cutoff precedes the choice of k. The width limit is inside Both. -/
theorem equivalences (pos : 0 < R f) (hp : 1 ≤ p) :
    R (Iterate.rule f ⟨p⟩ hp) = R f ∧
    ((∀ r : ℕ, 1 ≤ r → Both f 1 r) ↔
      ∀ r : ℕ, 1 ≤ r → Both (Iterate.rule f ⟨p⟩ hp) 1 r) ∧
    ((∀ r : ℕ, 1 ≤ r → Both f 1 r) ↔
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Both f p k) := by
  have coarse := (DeficitPowers.joint_power_iff f pos p hp).2
  have sampled := (DeficitPowers.joint_sampling_iff f pos p hp).1
  exact ⟨CollisionPowers.radius_power f p hp,
    (all_iff f).symm.trans (coarse.trans (all_iff _)), (all_iff f).symm.trans sampled⟩

/-- At width zero G is padded by zero and ringFamily uses width one.
Only positive widths are used to transfer a sampled estimate. -/
theorem deficit_pos (r n : ℕ) (hn : 0 < n) :
    G f ⟨r⟩ n = Deficit.G (ringFamily f n) r := by
  let w : Width := ⟨max n 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  have e : w.val = n := max_eq_left hn
  exact (congrArg (G f ⟨r⟩) e.symm).trans (by
    simp only [G, dif_pos w.pos]
    rfl)

theorem as_samples (h : Both f p k) : JointAssembly.Samples f p k (p*k) := by
  refine ⟨h.1,h.2.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [deficit_pos f (p*k) n hn, deficit_pos f p n hn]

theorem cover (hp : 1 ≤ p) (samples : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Both f p k)
    (T : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ T ≤ p*k ∧ JointAssembly.Samples f p k (p*k) := by
  obtain ⟨k,le,hk,both⟩ := samples T
  exact ⟨k,hk,le.trans (Nat.le_mul_of_pos_left k hp),as_samples f both⟩

theorem horizon (pos : 0 < R f) (hp : 1 ≤ p)
    (samples : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Both f p k)
    (T : ℕ) (ht : 1 ≤ T) :
    ∃ k : ℕ, 2 ≤ k ∧ T ≤ p*k ∧ JointAssembly.Joint f (p*k) ∧
      ∀ r : ℕ, 1 ≤ r → r ≤ T → JointAssembly.Joint f r := by
  obtain ⟨k,hk,le,both⟩ := cover f hp samples T
  have top := JointAssembly.sampled_joint f pos hp hk rfl both
  have c := JointAssembly.joint f pos (ht.trans le)
  have avoid := c.2.1.mp (c.1.mp top)
  refine ⟨k,hk,le,top,?_⟩
  intro r hr rt
  have fine := JointAssembly.joint f pos hr
  exact fine.1.mpr (fine.2.1.mpr (fun j hj => avoid j (hj.trans (rt.trans le))))

/-- The rate is uniform within the prescribed horizon. -/
theorem rates (pos : 0 < R f) (hp : 1 ≤ p)
    (samples : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Both f p k)
    (T : ℕ) (_ht : 1 ≤ T) :
    ∃ θ K : ℝ, ∃ N : ℕ, 0 < θ ∧ θ < R f ∧ 0 ≤ K ∧
      (∀ r : ℕ, 1 ≤ r → r ≤ T → ∀ a : ℕ, ∀ n ≥ N,
        |binError (ringFamily f) r a n| ≤ K * θ ^ n) ∧
      ∀ φ : ℕ → ℝ, ∀ r : ℕ, 1 ≤ r → r ≤ T →
        statError (ringFamily f) r φ =O[atTop] (fun n : ℕ => θ ^ n) := by
  obtain ⟨k,hk,le,both⟩ := cover f hp samples T
  obtain ⟨b,K,N,hb,lt,hK,bins,stats⟩ := JointAssembly.powerBins f pos hp hk rfl both
  exact ⟨b,K,N,hb,lt,hK,fun r hr rt => bins r hr (rt.trans le),
    fun φ r hr rt => stats φ r hr (rt.trans le)⟩

theorem unit_time (pos : 0 < R f) :
    (∀ r : ℕ, 1 ≤ r → Both f 1 r) ↔
      ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 2 ≤ k ∧ Both f 1 k :=
  (equivalences f pos (p := 1) le_rfl).2.2

/-- The two original sampling sets need not meet. -/
theorem separate (pos : 0 < R f) (hp : 1 ≤ p) (S U : Set ℕ)
    (cs : ∀ N : ℕ, ∃ k ∈ S, N ≤ k ∧ 2 ≤ k ∧ CollisionPowers.Comparison f p k)
    (gs : ∀ N : ℕ, ∃ k ∈ U, N ≤ k ∧ 2 ≤ k ∧ DeficitPowers.Comparison f p k) :
    (∀ r : ℕ, 1 ≤ r → Both f 1 r) ∧ (∀ k : ℕ, 1 ≤ k → Both f p k) := by
  have c := (CollisionPowers.sampling_iff f pos p hp).2.2.mpr (by
    intro N
    obtain ⟨k,_,h⟩ := cs N
    exact ⟨k,h⟩)
  have g := (DeficitPowers.sampling_iff f pos p hp).2.2.mpr (by
    intro N
    obtain ⟨k,_,h⟩ := gs N
    exact ⟨k,h⟩)
  exact ⟨(all_iff f).mp ⟨c,g⟩,fun k hk =>
    ⟨CollisionPowers.all_samples f pos p hp c k hk,DeficitPowers.all_samples f p hp g k hk⟩⟩

end P2A.SampleReview
