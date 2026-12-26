import P2A.Iterate
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite forward recoding with a right collar

Positions in a word increase to the right. At depth `j` the input has
`j * f.span` extra letters, even when the declared span is not minimal.
The right collar is read in the same spatial order as the output.
-/

namespace P2A.Collar

open P2A.Core
open scoped Classical

universe u
variable {A : Type u} [Fintype A]

/-- The length-`n` word starting at integer site `a`. -/
def readBlock (n : ℕ) (x : Line A) (a : ℤ) : Fin n → A :=
  fun i => x (a + i.val)

/-- The last `d` letters of a length-`n+d` word. -/
def suffix (n d : ℕ) (v : Fin (n + d) → A) : Fin d → A :=
  fun k => v ⟨n + k.val, by omega⟩

theorem suffix_readBlock (n d : ℕ) (x : Line A) (a : ℤ) :
    suffix n d (readBlock (n + d) x a) = readBlock d x (a + n) := by
  funext k
  simp only [suffix, readBlock, Nat.cast_add, add_assoc]

variable (f : Rule A) (j n : ℕ)

/-- The successive sites strictly to the right of output site `i`.
`Iterate.action` indexes its context using the product in the other order. -/
def context (v : Fin (n + j * f.span) → A) (i : Fin n) :
    Fin (f.span * j) → A :=
  fun k => v ⟨i.val + k.val + 1, by
    have hk : k.val < j * f.span := (Nat.mul_comm f.span j) ▸ k.isLt
    omega⟩

/-- The forward spatial block map, including depth zero. -/
def recode (v : Fin (n + j * f.span) → A) : Fin n → A :=
  fun i => Iterate.action f j (context f j n v i) (v ⟨i.val, by omega⟩)

theorem recode_zero (v : Fin (n + 0 * f.span) → A) (i : Fin n) :
    recode f 0 n v i = v ⟨i.val, by omega⟩ := rfl

/-- There is no translation of the starting site under forward recoding. -/
theorem recode_readBlock (x : Line A) (a : ℤ) :
    recode f j n (readBlock (n + j * f.span) x a) =
      readBlock n (f.lineAt ⟨j⟩ x) a := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [← Iterate.onLine f ⟨j + 1⟩ (Nat.succ_pos j)]
    funext i
    have h : context f (j + 1) n (readBlock (n + (j + 1) * f.span) x a) i =
        fun k => x (a + i.val + k.val + 1) := by
      funext k
      simp only [context, readBlock, Nat.cast_add, Nat.cast_one, add_assoc]
    unfold recode
    rw [h]
    rfl

/-- Recover all letters by moving the left edge of agreement one site
left at a time. The induction also covers an empty collar or output. -/
theorem recover {v w : Fin (n + j * f.span) → A}
    (out : recode f j n v = recode f j n w)
    (tail : suffix n (j * f.span) v = suffix n (j * f.span) w) : v = w := by
  have agree (m : ℕ) : ∀ i : Fin (n + j * f.span), n ≤ i.val + m → v i = w i := by
    induction m with
    | zero =>
      intro i hi
      have h := congrFun tail ⟨i.val - n, by omega⟩
      have e : (⟨n + (i.val - n), by omega⟩ : Fin (n + j * f.span)) = i :=
        Fin.ext (Nat.add_sub_of_le hi)
      change v ⟨n + (i.val - n), _⟩ = w ⟨n + (i.val - n), _⟩ at h
      rw [e] at h
      exact h
    | succ m ih =>
      intro i hi
      by_cases old : n ≤ i.val + m
      · exact ih i old
      let k : Fin n := ⟨i.val, by omega⟩
      have ctx : context f j n v k = context f j n w k := by
        funext r
        apply ih
        change n ≤ i.val + r.val + 1 + m
        omega
      have h := congrFun out k
      unfold recode at h
      rw [ctx] at h
      exact (Iterate.action f j (context f j n w k)).injective h
  funext i
  exact agree n i (by omega)

theorem recode_suffix_injective :
    Function.Injective (fun v => (recode f j n v, suffix n (j * f.span) v)) := by
  intro v w h
  exact recover f j n (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Any collection of distinct words with one common output embeds into
the set of collars. No closure or extendibility condition is required. -/
theorem card_le_of_constant (y : Fin n → A)
    (p : (Fin (n + j * f.span) → A) → Prop) [Fintype {v // p v}]
    (fixed : ∀ v, p v → recode f j n v = y) :
    Fintype.card {v // p v} ≤ Fintype.card A ^ (j * f.span) := by
  calc
    _ ≤ Fintype.card (Fin (j * f.span) → A) := by
      apply Fintype.card_le_of_injective (fun v => suffix n (j * f.span) v.val)
      intro v w h
      exact Subtype.ext (recover f j n ((fixed v v.property).trans (fixed w w.property).symm) h)
    _ = _ := Fintype.card_pi_const A _

theorem fibre_card_le (y : Fin n → A) :
    Fintype.card {v // recode f j n v = y} ≤ Fintype.card A ^ (j * f.span) :=
  card_le_of_constant f j n y (fun v => recode f j n v = y) (fun _ h => h)

theorem restricted_fibre_card_le (L : Set (Fin (n + j * f.span) → A)) (y : Fin n → A) :
    Fintype.card {v // v ∈ L ∧ recode f j n v = y} ≤ Fintype.card A ^ (j * f.span) :=
  card_le_of_constant f j n y (fun v => v ∈ L ∧ recode f j n v = y) (fun _ h => h.2)

/-- All spatial words occurring in the given collection of two-sided lines. -/
def language (m : ℕ) (X : Set (Line A)) : Set (Fin m → A) :=
  {v | ∃ x ∈ X, ∃ a : ℤ, readBlock m x a = v}

theorem recode_language (X : Set (Line A)) :
    recode f j n '' language (n + j * f.span) X =
      language n (f.lineAt ⟨j⟩ '' X) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, a, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, a, (recode_readBlock f j n x a).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, a, rfl⟩
    exact ⟨_, ⟨x, hx, a, rfl⟩, recode_readBlock f j n x a⟩

theorem language_fibre_card_le (X : Set (Line A)) (y : Fin n → A) :
    Fintype.card {v // v ∈ language (n + j * f.span) X ∧ recode f j n v = y} ≤
      Fintype.card A ^ (j * f.span) :=
  restricted_fibre_card_le f j n _ y

end P2A.Collar
