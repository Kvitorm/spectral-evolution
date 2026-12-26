import Mathlib.LinearAlgebra.Trace

namespace P2A.MatrixProbe

/-- The trace contribution of a whole primary component, including nontrivial nilpotent part. -/
theorem primaryTrace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (z : K)
    (h : IsNilpotent (T - algebraMap K (Module.End K V) z)) (k : ℕ) :
    LinearMap.trace K V (T ^ k) = (Module.finrank K V : K) * z ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, LinearMap.trace_one]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z ((Commute.refl T).pow_left k) h,
      ih, pow_succ, mul_comm z, mul_assoc]

end P2A.MatrixProbe
