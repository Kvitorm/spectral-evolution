import P2A.ClosedPairs
import P2A.DelayLinear
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Pair operators and the delay identities for total machines. -/

noncomputable section

namespace P2A.DelayOperator

open P2A.Core Module LinearMap

variable {S T A : Type*} [DecidableEq S] [DecidableEq T]

/-- Ordered distinct pairs carry complex-valued functions. -/
abbrev Space (U : Type*) := Pair U → ℂ

/-- Zero extension to all endpoints, including a merger. -/
def extend (f : Space S) (s t : S) : ℂ :=
  if h : s ≠ t then f ⟨(s, t), h⟩ else 0

@[simp] theorem extend_diag (f : Space S) (s : S) : extend f s s = 0 := by
  simp [extend]

@[simp] theorem extend_pair (f : Space S) (p : Pair S) :
    extend f p.val.1 p.val.2 = f p := by
  rw [extend, dif_pos p.property]

/-- Pull back, killing a source pair if its projection has merged. -/
def pull (R : S → T) : Space T →ₗ[ℂ] Space S where
  toFun f p := extend f (R p.val.1) (R p.val.2)
  map_add' f g := by
    funext p
    by_cases h : R p.val.1 = R p.val.2 <;> simp [extend, h]
  map_smul' c f := by
    funext p
    by_cases h : R p.val.1 = R p.val.2 <;> simp [extend, h]

theorem extend_pull (R : S → T) (f : Space T) (s t : S) :
    extend (pull R f) s t = extend f (R s) (R t) := by
  by_cases h : s = t
  · simp [h]
  · rw [extend, dif_pos h]
    rfl

/-- Sum the pullbacks for a finite family of endpoint maps. -/
def transfer {I : Type*} [Fintype I] (B : S → I → T) : Space T →ₗ[ℂ] Space S :=
  ∑ w, pull (fun s => B s w)

theorem extend_transfer {I : Type*} [Fintype I] (B : S → I → T) (f : Space T) (s t : S) :
    extend (transfer B f) s t = ∑ w, extend f (B s w) (B t w) := by
  by_cases h : s = t
  · simp [h]
  · rw [extend, dif_pos h, transfer, LinearMap.sum_apply, Finset.sum_apply]
    rfl

omit [DecidableEq S] in
theorem transfer_apply {I : Type*} [Fintype I] (B : S → I → T) (f : Space T) (p : Pair S) :
    (transfer B f) p = ∑ w, extend f (B p.val.1 w) (B p.val.2 w) := by
  rw [transfer, LinearMap.sum_apply, Finset.sum_apply]
  rfl

variable [Fintype S]

theorem sum_endpoint (f : Space S) (s t : S) :
    (∑ q : Pair S, (if s = q.val.1 ∧ t = q.val.2 then (1 : ℂ) else 0) * f q) =
      extend f s t := by
  by_cases h : s = t
  · subst t
    rw [extend_diag]
    exact Finset.sum_eq_zero fun q _ => by
      rw [if_neg (fun he => q.property (he.1.symm.trans he.2)), zero_mul]
  · let p : Pair S := ⟨(s, t), h⟩
    rw [Finset.sum_eq_single p]
    · rw [if_pos ⟨rfl, rfl⟩, one_mul, extend, dif_pos h]
    · intro q _ hq
      rw [if_neg (fun he => hq (Subtype.ext (Prod.ext he.1.symm he.2.symm))), zero_mul]
    · simp

variable [Fintype A]

/-- The natural ordered pair adjacency, cast entrywise and acting on columns. -/
def op (m : Machine S A) : End ℂ (Space S) :=
  Matrix.toLin' ((Nat.castRingHom ℂ).mapMatrix m.pairGraph.adj)

theorem pow_apply (m : Machine S A) (n : ℕ) (f : Space S) (p : Pair S) :
    ((op m ^ n) f) p =
      ∑ w : Word A ⟨n⟩, extend f (m.run p.val.1 w) (m.run p.val.2 w) := by
  rw [op, ← Matrix.toLin'_pow, ← map_pow, Matrix.toLin'_apply]
  change (∑ q, ((m.pairGraph.adj ^ n) p q : ℂ) * f q) = _
  simp only [ClosedPairs.entry_count, ClosedPairs.hits, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => sum_endpoint f _ _

/-- Also valid for a diagonal starting pair. -/
theorem extend_pow (m : Machine S A) (n : ℕ) (f : Space S) (s t : S) :
    extend ((op m ^ n) f) s t =
      ∑ w : Word A ⟨n⟩, extend f (m.run s w) (m.run t w) := by
  by_cases h : s = t
  · simp [h]
  · rw [extend, dif_pos h]
    exact pow_apply m n f ⟨(s, t), h⟩

variable [Fintype T]

omit [DecidableEq S] [DecidableEq T] in
/-- A letterwise intertwiner transports every run, in consumption order. -/
theorem run_map (m : Machine S A) (k : Machine T A) (R : S → T)
    (step : ∀ s a, R (m.step s a) = k.step (R s) a)
    {n : ScanLength} (s : S) (w : Word A n) :
    R (m.run s w) = k.run (R s) w := by
  unfold Machine.run
  generalize List.ofFn w = l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.foldl_cons, ih, step]

/-- The full power identity, without any assumptions on R's fibers. -/
theorem intertwine_pow (m : Machine S A) (k : Machine T A) (R : S → T)
    (step : ∀ s a, R (m.step s a) = k.step (R s) a) (n : ℕ) :
    (op m ^ n).comp (pull R) = (pull R).comp (op k ^ n) := by
  apply LinearMap.ext
  intro f
  funext p
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pow_apply]
  change _ = extend ((op k ^ n) f) (R p.val.1) (R p.val.2)
  rw [extend_pow]
  apply Finset.sum_congr rfl
  intro w _
  rw [extend_pull, run_map m k R step, run_map m k R step]

theorem intertwine (m : Machine S A) (k : Machine T A) (R : S → T)
    (step : ∀ s a, R (m.step s a) = k.step (R s) a) :
    (op m).comp (pull R) = (pull R).comp (op k) := by
  simpa only [pow_one] using intertwine_pow m k R step 1

omit [Fintype T] in
/-- A length-d source run depends only on the projected starting state. -/
theorem source_power (m : Machine S A) (R : S → T) (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hm : ∀ s w, m.run (k := ⟨d⟩) s w = B (R s) w) :
    op m ^ d = (pull R).comp (transfer B) := by
  apply LinearMap.ext
  intro f
  funext p
  rw [pow_apply, LinearMap.comp_apply]
  change _ = extend (transfer B f) (R p.val.1) (R p.val.2)
  rw [extend_transfer]
  exact Finset.sum_congr rfl fun w _ => by rw [hm, hm]

omit [Fintype S] in
/-- Every length-d target run lands in the image through the same B. -/
theorem target_power (k : Machine T A) (R : S → T) (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hk : ∀ u w, k.run (k := ⟨d⟩) u w = R (B u w)) :
    op k ^ d = (transfer B).comp (pull R) := by
  apply LinearMap.ext
  intro f
  funext p
  rw [pow_apply, LinearMap.comp_apply, transfer_apply]
  exact Finset.sum_congr rfl fun w _ => by rw [extend_pull, hk, hk]

omit [Fintype S] in
theorem ker_le (k : Machine T A) (R : S → T) (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hk : ∀ u w, k.run (k := ⟨d⟩) u w = R (B u w)) :
    ker (pull R) ≤ ker (op k ^ d) := by
  intro f hf
  rw [mem_ker, target_power k R d B hk, LinearMap.comp_apply, mem_ker.mp hf, map_zero]

omit [Fintype T] in
theorem range_le (m : Machine S A) (R : S → T) (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hm : ∀ s w, m.run (k := ⟨d⟩) s w = B (R s) w) :
    range (op m ^ d) ≤ range (pull R) := by
  rw [source_power m R d B hm]
  rintro _ ⟨f, rfl⟩
  exact ⟨transfer B f, rfl⟩

section Delay

variable (m : Machine S A) (k : Machine T A) (R : S → T)
    (step : ∀ s a, R (m.step s a) = k.step (R s) a)
    (d : ℕ) (B : T → Word A ⟨d⟩ → S)
    (hm : ∀ s w, m.run (k := ⟨d⟩) s w = B (R s) w)
    (hk : ∀ u w, k.run (k := ⟨d⟩) u w = R (B u w))

include step hm hk in
theorem delay :
    (op m).comp (pull R) = (pull R).comp (op k) ∧
    ker (pull R) ≤ ker (op k ^ d) ∧ range (op m ^ d) ≤ range (pull R) :=
  ⟨intertwine m k R step, ker_le k R d B hk, range_le m R d B hm⟩

variable {z : ℂ} (hz : z ≠ 0)

include step hm hk hz in
theorem shifted (j : ℕ) :
    Function.Bijective (DelayLinear.kernelMap (op m) (op k) (pull R)
      (intertwine m k R step) z j) ∧
    finrank ℂ (ker ((op k - z • 1) ^ j)) = finrank ℂ (ker ((op m - z • 1) ^ j)) := by
  obtain ⟨h, hker, hran⟩ := delay m k R step d B hm hk
  exact ⟨DelayLinear.kernelMap_bijective _ _ _ h d hker hran hz j,
    DelayLinear.finrank_ker_eq _ _ _ h d hker hran hz j⟩

include step hm hk hz in
/-- Pullback realizes similarity on each full nonzero primary space. -/
theorem primary :
    ∃ e : (op k).maxGenEigenspace z ≃ₗ[ℂ] (op m).maxGenEigenspace z,
      ∀ x : (op k).maxGenEigenspace z, (e x : Space S) = pull R x.val ∧
        e (DelayLinear.primaryEnd (op k) z x) = DelayLinear.primaryEnd (op m) z (e x) := by
  obtain ⟨h, hker, hran⟩ := delay m k R step d B hm hk
  exact ⟨DelayLinear.primaryEquiv _ _ _ h d hker hran hz, fun x =>
    ⟨DelayLinear.primaryEquiv_apply _ _ _ h d hker hran hz x,
      DelayLinear.primary_intertwine _ _ _ h d hker hran hz x⟩⟩

end Delay
end P2A.DelayOperator
