import P2A.Core
import Mathlib.Data.Set.Card

/-! Finite-horizon cancellation for families of objects. Ages range
from zero to t-1. The two local image laws are needed only before the last age. -/
namespace P2A.OrbitCancellation
open P2A.Core

universe u
variable {B : Type u} (g : B → B) (Y U : Set B) (t : ℕ)

/-- Every tested successor lies in the initial family exactly at a hit of U. -/
def Hit : Prop :=
  ∀ a : ℕ, a + 1 < t → ∀ y ∈ Y, g (g^[a] y) ∈ Y ↔ g^[a] y ∈ U

/-- The two predecessor ages need not coincide. -/
def Merge : Prop :=
  ∀ a b : ℕ, a + 1 < t → b + 1 < t → ∀ y ∈ Y, ∀ z ∈ Y,
    g^[a] y ≠ g^[b] z → g (g^[a] y) = g (g^[b] z) →
      g^[a] y ∈ U ∧ g^[b] z ∈ U

def Avoid : Prop := ∀ a : ℕ, a + 1 < t → ∀ y ∈ Y, g^[a] y ∉ U

def NoReturn : Prop := ∀ a : ℕ, 0 < a → a < t → ∀ y ∈ Y, g^[a] y ∉ Y

def orbit (p : Fin t × Y) : B := g^[p.1.val] p.2.val

theorem avoid_iff (hit : Hit g Y U t) : Avoid g Y U t ↔ NoReturn g Y t := by
  constructor
  · intro av n hn hnt y hy
    cases n with
    | zero => omega
    | succ a =>
      rw [Function.iterate_succ_apply']
      exact fun h => av a hnt y hy ((hit a hnt y hy).mp h)
  · intro nr a ha y hy h
    apply nr (a+1) (Nat.succ_pos a) ha y hy
    rw [Function.iterate_succ_apply']
    exact (hit a ha y hy).mpr h

/-- Cancel equal successors until one age vanishes. A positive remaining
age would be a return to the initial family. -/
theorem injective_iff (hit : Hit g Y U t) (merge : Merge g Y U t) :
    Function.Injective (orbit g Y t) ↔ NoReturn g Y t := by
  constructor
  · intro inj a pos ha y hy h
    have e : ((⟨a, ha⟩, ⟨y, hy⟩) : Fin t × Y) =
        (⟨0, by omega⟩, ⟨g^[a] y, h⟩) := inj rfl
    have hz : a = 0 := congrArg (fun p : Fin t × Y => p.1.val) e
    omega
  · intro nr
    have av := (avoid_iff g Y U t hit).mpr nr
    have cancel (a b : ℕ) (ha : a < t) (hb : b < t) (y z : Y)
        (eq : g^[a] y.val = g^[b] z.val) : a = b ∧ y = z := by
      induction a generalizing b with
      | zero =>
        cases b with
        | zero => exact ⟨rfl, Subtype.ext eq⟩
        | succ b =>
          exact (nr _ (Nat.succ_pos b) hb z.val z.property (by rw [← eq]; exact y.property)).elim
      | succ a ih =>
        cases b with
        | zero =>
          exact (nr _ (Nat.succ_pos a) ha y.val y.property (by rw [eq]; exact z.property)).elim
        | succ b =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at eq
          have prev : g^[a] y.val = g^[b] z.val := by
            by_contra ne
            exact av a ha y.val y.property
              (merge a b ha hb y.val y.property z.val z.property ne eq).1
          obtain ⟨e, h⟩ := ih b (by omega) (by omega) prev
          exact ⟨congrArg Nat.succ e, h⟩
    rintro ⟨a, y⟩ ⟨b, z⟩ eq
    obtain ⟨e, h⟩ := cancel _ _ a.isLt b.isLt y z eq
    exact Prod.ext (Fin.ext e) h

/-- Across ages, disjointness is disjointness of sets of objects.
Within one age, preserving cardinality rules out merged seeds. -/
theorem generations (hY : Y.Finite) :
    Function.Injective (orbit g Y t) ↔
      (Pairwise fun a b : Fin t => Disjoint (g^[a.val] '' Y) (g^[b.val] '' Y)) ∧
      ∀ a : Fin t, (g^[a.val] '' Y).ncard = Y.ncard := by
  constructor
  · intro inj
    constructor
    · intro a b ne
      apply Set.disjoint_left.mpr
      rintro x ⟨y, hy, ey⟩ ⟨z, hz, ez⟩
      have e : ((a, ⟨y, hy⟩) : Fin t × Y) = (b, ⟨z, hz⟩) := inj (ey.trans ez.symm)
      exact ne (congrArg Prod.fst e)
    · intro a
      apply (Set.ncard_image_iff hY).mpr
      intro y hy z hz eq
      have e : ((a, ⟨y, hy⟩) : Fin t × Y) = (a, ⟨z, hz⟩) := inj eq
      exact congrArg (fun p : Fin t × Y => p.2.val) e
  · rintro ⟨dis, cards⟩ ⟨a, y⟩ ⟨b, z⟩ eq
    change g^[a.val] y.val = g^[b.val] z.val at eq
    have ab : a = b := by
      by_contra ne
      exact Set.disjoint_left.mp (dis ne)
        ⟨y.val, y.property, eq⟩ ⟨z.val, z.property, rfl⟩
    subst b
    have inj : Set.InjOn (g^[a.val]) Y := (Set.ncard_image_iff hY).mp (cards a)
    exact Prod.ext rfl (Subtype.ext (inj y.property z.property eq))

/-- The bound and its exact injectivity criterion need no image laws. -/
theorem count (hY : Y.Finite) :
    (⋃ a : Fin t, g^[a.val] '' Y).Finite ∧
    (⋃ a : Fin t, g^[a.val] '' Y).ncard ≤ t * Y.ncard ∧
    ((⋃ a : Fin t, g^[a.val] '' Y).ncard = t * Y.ncard ↔
      Function.Injective (orbit g Y t)) := by
  classical
  letI := hY.fintype
  have prod : orbit g Y t '' Set.univ = ⋃ a : Fin t, g^[a.val] '' Y := by
    ext x
    constructor
    · rintro ⟨⟨a, y⟩, _, rfl⟩
      exact Set.mem_iUnion.mpr ⟨a, y.val, y.property, rfl⟩
    · intro hx
      obtain ⟨a, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨(a, ⟨y, hy⟩), Set.mem_univ _, rfl⟩
  have val : (Subtype.val : Y → B) '' Set.univ = Y := by
    ext y
    exact ⟨by rintro ⟨x, _, rfl⟩; exact x.property,
      fun hy => ⟨⟨y, hy⟩, Set.mem_univ _, rfl⟩⟩
  have seed : Nat.card Y = Y.ncard := by
    have e := (Set.ncard_image_iff (s := (Set.univ : Set Y))
      (f := Subtype.val) (Set.toFinite _)).mpr Subtype.val_injective.injOn
    rw [val, Set.ncard_univ] at e
    exact e.symm
  have card : (Set.univ : Set (Fin t × Y)).ncard = t * Y.ncard := by
    rw [Set.ncard_univ, Nat.card_prod, Nat.card_fin, seed]
  rw [← prod, ← card]
  refine ⟨(Set.toFinite _).image _, Set.ncard_image_le (Set.toFinite _), ?_⟩
  rw [Set.ncard_image_iff (Set.toFinite _)]
  exact ⟨fun h _ _ e => h (Set.mem_univ _) (Set.mem_univ _) e, fun h => h.injOn⟩

/-- One criterion for all the finite-family conclusions. -/
theorem criteria (hY : Y.Finite) (hit : Hit g Y U t) (merge : Merge g Y U t) :
    (Avoid g Y U t ↔ NoReturn g Y t) ∧
    (Function.Injective (orbit g Y t) ↔ NoReturn g Y t) ∧
    (((Pairwise fun a b : Fin t => Disjoint (g^[a.val] '' Y) (g^[b.val] '' Y)) ∧
      ∀ a : Fin t, (g^[a.val] '' Y).ncard = Y.ncard) ↔ NoReturn g Y t) ∧
    (⋃ a : Fin t, g^[a.val] '' Y).ncard ≤ t * Y.ncard ∧
    ((⋃ a : Fin t, g^[a.val] '' Y).ncard = t * Y.ncard ↔ NoReturn g Y t) := by
  have e := injective_iff g Y U t hit merge
  obtain ⟨_, le, eqv⟩ := count g Y t hY
  exact ⟨avoid_iff g Y U t hit, e, (generations g Y t hY).symm.trans e, le, eqv.trans e⟩

section Lines
variable {A : Type u} [Fintype A] (f : Rule A)

/-- An object here is a whole set of configurations. -/
def forward (n : ℕ) (X : Set (Line A)) : Set (Line A) := f.lineAt ⟨n⟩ '' X

theorem iterate_image (n : ℕ) :
    (fun X : Set (Line A) => f.onLine '' X)^[n] = forward f n := by
  induction n with
  | zero =>
    funext X
    simp [forward, Rule.lineAt]
  | succ n ih =>
    funext X
    rw [Function.iterate_succ_apply', ih]
    simp only [forward, Rule.lineAt, Set.image_image, Function.iterate_succ_apply']

/-- Conditional family criterion. Both image laws concern generated
objects only. Disjointness here excludes repetition of a whole object. -/
theorem line_criteria (S I : Set (Set (Line A))) (n : ℕ) (hs : S.Finite)
    (hit : ∀ a : ℕ, a + 1 < n → ∀ X ∈ S,
      f.onLine '' forward f a X ∈ S ↔ forward f a X ∈ I)
    (merge : ∀ a b : ℕ, a + 1 < n → b + 1 < n → ∀ X ∈ S, ∀ Z ∈ S,
      forward f a X ≠ forward f b Z →
      f.onLine '' forward f a X = f.onLine '' forward f b Z →
      forward f a X ∈ I ∧ forward f b Z ∈ I) :
    let nr := ∀ a : ℕ, 0 < a → a < n → ∀ X ∈ S, forward f a X ∉ S
    ((∀ a : ℕ, a + 1 < n → ∀ X ∈ S, forward f a X ∉ I) ↔ nr) ∧
    (Function.Injective (fun p : Fin n × S => forward f p.1.val p.2.val) ↔ nr) ∧
    (((Pairwise fun a b : Fin n => Disjoint (forward f a.val '' S) (forward f b.val '' S)) ∧
      ∀ a : Fin n, (forward f a.val '' S).ncard = S.ncard) ↔ nr) ∧
    (⋃ a : Fin n, forward f a.val '' S).ncard ≤ n * S.ncard ∧
    ((⋃ a : Fin n, forward f a.val '' S).ncard = n * S.ncard ↔ nr) := by
  have th := criteria (fun X : Set (Line A) => f.onLine '' X) S I n hs
  unfold orbit at th
  simp only [Hit, Merge, Avoid, NoReturn, iterate_image] at th
  exact th hit merge

end Lines
end P2A.OrbitCancellation
