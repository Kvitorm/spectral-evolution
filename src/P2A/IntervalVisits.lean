import P2A.LiftChains
import P2A.IntervalLift

/-! Critical visits within an induced first-difference interval. -/
namespace P2A.IntervalVisits

open P2A.Core P2A.Cascade P2A.IntervalLift P2A.CriticalLift P2A.LiftChains
open scoped Classical

universe u
variable {A : Type u} [Fintype A] [DecidableEq A] (f : Rule A)
  (t r : Depth) (i : ℕ) (fit : i + r.val ≤ t.val)

local notation "W" => restricted f t r i fit
local notation "B" => Machine.pairGraph (machine f r)

/-- The maximum counts distinct critical classes visited on one walk.
The short graph supplies the common value. Attains uses exact chain lengths,
while the walk equivalence compares lower bounds on visit counts. -/
theorem interval_transfer (_hr : 0 < r.val) (pos : 0 < rho B) :
    (∀ k, Attains W k ↔ Attains B k) ∧ maximum W = maximum B ∧
    (∀ k : ℕ, (∃ x y n, ∃ p : (W).Walk x y n, k ≤ (visits p).length) ↔
      ∃ a b m, ∃ q : (B).Walk a b m, k ≤ (visits q).length) ∧
    (∃ x y n, ∃ p : (W).Walk x y n, (visits p).length = maximum B) ∧
    (∃ a b m, ∃ q : (B).Walk a b m, (visits q).length = maximum B) ∧
    (∀ x y n, ∀ p : (W).Walk x y n, (visits p).length ≤ maximum B) ∧
    (∀ a b m, ∀ q : (B).Walk a b m, (visits q).length ≤ maximum B) :=
  LiftChains.transfer (IntervalLift.lift f t r i fit) pos

end P2A.IntervalVisits
