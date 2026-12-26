import P2A.LanguagePresentation
import P2A.OrbitCancellation

open P2A.Core P2A.TwoSidedLabels P2A.LabelCounts P2A.Walks

/-! Compare finite path languages by saturating the product of the two
subset machines. The algorithms use only the given finite presentations. -/
namespace P2A.LanguageDecision
universe u v w x y z
variable {A : Type u} {V : Type v} {E : Type w} {W : Type x} {F : Type y}
    {S : Type z}

section Machines
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq A]
    (G : Graph V E) (l : E → A)
variable [Fintype W] [Fintype F] [DecidableEq W]
    (H : Graph W F) (r : F → A)

/-- Keep every destination reached on the chosen letter, including
destinations of different named edges with the same source. -/
def advance (s : Finset V) (a : A) : Finset V :=
  (Finset.univ.filter fun e => G.src e ∈ s ∧ l e = a).image G.dst

def paired (s : Finset V × Finset W) (a : A) : Finset V × Finset W :=
  (advance G l s.1 a, advance H r s.2 a)

def agrees (s : Finset V × Finset W) : Bool :=
  decide (s.1.Nonempty ↔ s.2.Nonempty)

end Machines

section Search
variable [Fintype A] [DecidableEq S] (δ : S → A → S) (start : S)

def expand (s : Finset S) : Finset S :=
  s ∪ s.biUnion (fun q => Finset.univ.image (δ q))

def layer (k : ℕ) : Finset S :=
  (expand δ)^[k] {start}

end Search

section Test
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq A]
    (G : Graph V E) (l : E → A)
variable [Fintype W] [Fintype F] [DecidableEq W]
    (H : Graph W F) (r : F → A)
variable [Fintype A]

def budget (V : Type v) (W : Type x) [Fintype V] [Fintype W] : ℕ :=
  2 ^ Fintype.card V * 2 ^ Fintype.card W

/-- All vertices are initial. Every reached vertex is accepting. -/
def equalTest : Bool :=
  decide (∀ s ∈ layer (paired G l H r) (Finset.univ, Finset.univ) (budget V W),
    agrees s = true)

end Test

section Reading
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq A]
    (G : Graph V E) (l : E → A)
variable [Fintype W] [Fintype F] [DecidableEq W]
    (H : Graph W F) (r : F → A)

theorem advance_iff (s : Finset V) (a : A) (y : V) :
    y ∈ advance G l s a ↔ ∃ e, G.src e ∈ s ∧ l e = a ∧ G.dst e = y := by
  simp [advance, and_assoc]

/-- Endpoint semantics, with arbitrary initial subset. -/
theorem read_iff (n : ℕ) (a : Fin n → A) (s : Finset V) (y : V) :
    y ∈ (List.ofFn a).foldl (advance G l) s ↔
      ∃ x ∈ s, ∃ p : G.Walk x y n, read G l p = a := by
  induction n generalizing s with
  | zero =>
    simp only [List.ofFn_zero, List.foldl_nil]
    constructor
    · intro h
      exact ⟨y,h,.nil y,funext fun i => Fin.elim0 i⟩
    · rintro ⟨x,h,p,_⟩
      cases p
      exact h
  | succ n ih =>
    rw [List.ofFn_succ, List.foldl_cons, ih]
    constructor
    · rintro ⟨v,hv,p,hp⟩
      obtain ⟨e,he,h₀,rfl⟩ := (advance_iff G l s _ v).mp hv
      refine ⟨G.src e,he,.cons e p,?_⟩
      funext i
      cases i using Fin.cases with
      | zero => simpa only [LabelCounts.read, Fin.cons_zero] using h₀
      | succ i => simpa only [LabelCounts.read, Fin.cons_succ] using congrFun hp i
    · rintro ⟨x,hx,p,hp⟩
      cases p with
      | cons e q =>
        refine ⟨G.dst e,(advance_iff G l _ _ _).mpr ⟨e,hx,?_,rfl⟩,q,?_⟩
        · simpa only [LabelCounts.read, Fin.cons_zero] using congrFun hp 0
        · funext i
          simpa only [LabelCounts.read, Fin.cons_succ] using congrFun hp i.succ

theorem accepted (n : ℕ) (a : Fin n → A) :
    ((List.ofFn a).foldl (advance G l) Finset.univ).Nonempty ↔
      a ∈ language G l n := by
  rw [mem_language]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,_,p,hp⟩ := (read_iff G l n a _ y).mp hy
    exact ⟨⟨x,y,p⟩,hp⟩
  · rintro ⟨⟨x,y,p⟩,hp⟩
    exact ⟨y,(read_iff G l n a _ y).mpr ⟨x,Finset.mem_univ _,p,hp⟩⟩

theorem split_run (as : List A) (s : Finset V × Finset W) :
    as.foldl (paired G l H r) s =
      (as.foldl (advance G l) s.1, as.foldl (advance H r) s.2) := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (paired G l H r s a)

theorem agreement_iff (n : ℕ) (a : Fin n → A) :
    agrees ((List.ofFn a).foldl (paired G l H r) (Finset.univ, Finset.univ)) = true ↔
      (a ∈ language G l n ↔ a ∈ language H r n) := by
  rw [split_run, agrees, decide_eq_true_eq]
  exact iff_congr (accepted G l n a) (accepted H r n a)

end Reading

section Bound
variable [Fintype A] [DecidableEq S] (δ : S → A → S) (start : S)

theorem expansion (s : Finset S) (z : S) :
    z ∈ expand δ s ↔ z ∈ s ∨ ∃ q ∈ s, ∃ a, δ q a = z := by
  simp [expand]

theorem layer_next (k : ℕ) :
    layer δ start (k+1) = expand δ (layer δ start k) :=
  Function.iterate_succ_apply' _ _ _

theorem reachable (k : ℕ) (z : S) (hz : z ∈ layer δ start k) :
    ∃ w : List A, w.length ≤ k ∧ w.foldl δ start = z := by
  induction k generalizing z with
  | zero =>
    change z ∈ ({start} : Finset S) at hz
    exact ⟨[],le_rfl,(Finset.mem_singleton.mp hz).symm⟩
  | succ k ih =>
    rw [layer_next, expansion] at hz
    rcases hz with h | ⟨q,hq,a,rfl⟩
    · obtain ⟨w,b,e⟩ := ih z h
      exact ⟨w,Nat.le_succ_of_le b,e⟩
    · obtain ⟨w,b,rfl⟩ := ih q hq
      exact ⟨w ++ [a],by simpa using b,by simp⟩

/-- Before saturation each round adds at least one new pair. -/
theorem growing (k : ℕ) :
    expand δ (layer δ start k) ≠ layer δ start k → k < (layer δ start k).card := by
  induction k with
  | zero =>
    intro _
    change 0 < ({start} : Finset S).card
    simp
  | succ k ih =>
    intro ne
    have prev : expand δ (layer δ start k) ≠ layer δ start k := by
      intro fixed
      apply ne
      rwa [layer_next, fixed]
    have strict : layer δ start k ⊂ expand δ (layer δ start k) := by
      have inc : layer δ start k ⊆ expand δ (layer δ start k) :=
        fun z hz => (expansion δ _ z).mpr (Or.inl hz)
      exact ⟨inc, fun rev => prev (Finset.Subset.antisymm rev inc)⟩
    rw [layer_next]
    exact lt_of_le_of_lt (ih prev) (Finset.card_lt_card strict)

theorem saturated [Fintype S] (k : ℕ) (hk : Fintype.card S ≤ k) :
    expand δ (layer δ start k) = layer δ start k := by
  by_contra ne
  exact (not_lt_of_ge ((Finset.card_le_univ _).trans hk)) (growing δ start k ne)

theorem all_runs [Fintype S] (k : ℕ) (hk : Fintype.card S ≤ k) (w : List A) :
    w.foldl δ start ∈ layer δ start k := by
  have seed (i : ℕ) : start ∈ layer δ start i := by
    induction i with
    | zero => exact Finset.mem_singleton_self _
    | succ i ih => rw [layer_next, expansion]; exact Or.inl ih
  have keep (u : List A) (q : S) (hq : q ∈ layer δ start k) :
      u.foldl δ q ∈ layer δ start k := by
    induction u generalizing q with
    | nil => exact hq
    | cons a u ih =>
      apply ih (δ q a)
      rw [← saturated δ start k hk, expansion]
      exact Or.inr ⟨q,hq,a,rfl⟩
  exact keep w start (seed k)

end Bound

section Correctness
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq A]
    (G : Graph V E) (l : E → A)
variable [Fintype W] [Fintype F] [DecidableEq W]
    (H : Graph W F) (r : F → A)
variable [Fintype A]

theorem budget_eq (V : Type v) (W : Type x) [Fintype V] [Fintype W] :
    budget V W = Fintype.card (Finset V × Finset W) := by
  simp [budget, Fintype.card_finset]

theorem bounded_test :
    equalTest G l H r = true ↔ ∀ n ≤ budget V W, language G l n = language H r n := by
  rw [equalTest, decide_eq_true_eq]
  constructor
  · intro h n _
    ext a
    exact (agreement_iff G l H r n a).mp
      (h _ (all_runs _ _ _ (budget_eq V W).ge (List.ofFn a)))
  · intro h s hs
    obtain ⟨w,hw,rfl⟩ := reachable _ _ _ s hs
    have same := (agreement_iff G l H r w.length w.get).mpr (by rw [h _ hw])
    simpa only [List.ofFn_get] using same

theorem language_iff :
    equalTest G l H r = true ↔ ∀ n, language G l n = language H r n := by
  constructor
  · intro h n
    rw [equalTest, decide_eq_true_eq] at h
    ext a
    exact (agreement_iff G l H r n a).mp
      (h _ (all_runs _ _ _ (budget_eq V W).ge (List.ofFn a)))
  · exact fun h => (bounded_test G l H r).mpr (fun n _ => h n)

end Correctness

section Spatial
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq A]
    (G : Graph V E) (l : E → A)
variable [Fintype W] [Fintype F] [DecidableEq W]
    (H : Graph W F) (r : F → A)

theorem interval_iff (z : Line A) :
    z ∈ presented G l ↔ ∀ (s : ℤ) (n : ℕ),
      (fun i : Fin n => z (-(s+i.val))) ∈ language G l n := by
  rw [LanguagePresentation.finite_test]
  constructor
  · intro h s n
    obtain ⟨x,y,q,hq⟩ := h s n
    exact (mem_language G l _).mpr ⟨⟨x,y,q⟩,funext hq⟩
  · intro h s n
    obtain ⟨⟨x,y,q⟩,hq⟩ := (mem_language G l _).mp (h s n)
    exact ⟨x,y,q,fun i => congrFun hq i⟩

/-- Cyclicity is needed on the way back from lines to finite paths. -/
theorem words_lines (hg : G.cyclic Set.univ) (hh : H.cyclic Set.univ) :
    (∀ n, language G l n = language H r n) ↔ presented G l = presented H r := by
  constructor
  · intro h
    ext z
    simp only [interval_iff, h]
  · intro h n
    apply Finset.image_injective (reverseWord_involutive (A := A) (k := ⟨n⟩)).injective
    apply Finset.coe_injective
    rw [← LanguagePresentation.spatial_words G l hg n,
      ← LanguagePresentation.spatial_words H r hh n]
    simp only [blocks, h]

theorem shift_iff [Fintype A] (hg : G.cyclic Set.univ) (hh : H.cyclic Set.univ) :
    equalTest G l H r = true ↔ presented G l = presented H r :=
  (language_iff G l H r).trans (words_lines G l H r hg hh)

end Spatial

section Families
variable [Fintype A] [DecidableEq A]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    {U : ι → Type v} {B : ι → Type w}
    [∀ i, Fintype (U i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (U i)]
    (P : ∀ i, Graph (U i) (B i)) (b : ∀ i, B i → A)

/-- A finite code for an object is the set of its indices in the supplied family. -/
def code (i : ι) : Finset ι :=
  Finset.univ.filter fun k => equalTest (P i) (b i) (P k) (b k) = true

def distinctCount : ℕ :=
  (Finset.univ.image (code P b)).card

omit [DecidableEq ι] in
theorem code_iff (cyc : ∀ i, (P i).cyclic Set.univ) (i k : ι) :
    k ∈ code P b i ↔ presented (P i) (b i) = presented (P k) (b k) := by
  simp only [code, Finset.mem_filter, Finset.mem_univ, true_and,
    shift_iff _ _ _ _ (cyc i) (cyc k)]

omit [DecidableEq ι] in
theorem same_code (cyc : ∀ i, (P i).cyclic Set.univ) (i k : ι) :
    code P b i = code P b k ↔ presented (P i) (b i) = presented (P k) (b k) := by
  constructor
  · intro h
    apply (code_iff P b cyc i k).mp
    rw [h]
    exact (code_iff P b cyc k k).mpr rfl
  · intro h
    ext a
    rw [code_iff P b cyc,code_iff P b cyc,h]

/-- The auxiliary encoding on arbitrary shifts is confined to the proof.
The algorithm compares only supplied finite machines. -/
theorem count_eq (cyc : ∀ i, (P i).cyclic Set.univ) :
    distinctCount P b = (Set.range fun i => presented (P i) (b i)).ncard := by
  classical
  let X := fun i => presented (P i) (b i)
  let tag := fun Z : Set (Line A) => Finset.univ.filter (fun i => Z = X i)
  have enc (i : ι) : tag (X i) = code P b i := by
    ext k
    simp only [tag, Finset.mem_filter, Finset.mem_univ, true_and, code_iff P b cyc, X]
  have inj : Set.InjOn tag (Set.range X) := by
    rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩ e
    rw [enc,enc] at e
    exact (same_code P b cyc i k).mp e
  have img : tag '' Set.range X = ↑(Finset.univ.image (code P b)) := by
    ext s
    rw [Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,Finset.mem_univ _,(enc i).symm⟩
    · rintro ⟨i,_,rfl⟩
      exact ⟨X i,⟨i,rfl⟩,enc i⟩
  have eq := (Set.ncard_image_iff (Set.finite_range X)).mpr inj
  rw [img,Set.ncard_coe_finset] at eq
  exact eq

end Families

section Generations
variable [Fintype A] [DecidableEq A]
    {ι : Type z} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {U : Fin t × ι → Type v} {B : Fin t × ι → Type w}
    [∀ i, Fintype (U i)] [∀ i, Fintype (B i)] [∀ i, DecidableEq (U i)]
    (P : ∀ i, Graph (U i) (B i)) (b : ∀ i, B i → A)
local notation "obj" => (fun p => presented (P p) (b p))

/-- No whole shift appears in two different generations. -/
def across : Bool :=
  decide (∀ a d : Fin t, a ≠ d → ∀ i k : ι,
    equalTest (P (a,i)) (b (a,i)) (P (d,k)) (b (d,k)) ≠ true)

def within : Bool :=
  decide (∀ a : Fin t, ∀ i k : ι,
    equalTest (P (a,i)) (b (a,i)) (P (a,k)) (b (a,k)) = true → i = k)

def generationTest : Bool := across P b && within P b

omit [DecidableEq ι] in
theorem across_iff (cyc : ∀ i, (P i).cyclic Set.univ) :
    across P b = true ↔ Pairwise (fun a d : Fin t =>
      Disjoint (Set.range fun i => obj (a,i)) (Set.range fun i => obj (d,i))) := by
  rw [across, decide_eq_true_eq]
  constructor
  · intro h a d ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨k,eq⟩
    exact h a d ne i k ((shift_iff _ _ _ _ (cyc (a,i)) (cyc (d,k))).mpr eq.symm)
  · intro h a d ne i k e
    have eq := (shift_iff _ _ _ _ (cyc (a,i)) (cyc (d,k))).mp e
    exact Set.disjoint_left.mp (h ne) ⟨i,eq⟩ ⟨k,rfl⟩

theorem within_iff (cyc : ∀ i, (P i).cyclic Set.univ) :
    within P b = true ↔ ∀ a : Fin t, Function.Injective (fun i => obj (a,i)) := by
  rw [within, decide_eq_true_eq]
  exact ⟨fun h a i k e => h a i k ((shift_iff _ _ _ _ (cyc (a,i)) (cyc (a,k))).mpr e),
    fun h a i k e => h a ((shift_iff _ _ _ _ (cyc (a,i)) (cyc (a,k))).mp e)⟩

theorem generations_iff (cyc : ∀ i, (P i).cyclic Set.univ) :
    generationTest P b = true ↔ Function.Injective obj := by
  rw [generationTest,Bool.and_eq_true,across_iff P b cyc,within_iff P b cyc]
  constructor
  · rintro ⟨dis,inj⟩ ⟨a,i⟩ ⟨d,k⟩ eq
    have ad : a = d := by
      by_contra ne
      exact Set.disjoint_left.mp (dis ne) ⟨i,eq⟩ ⟨k,rfl⟩
    subst d
    exact Prod.ext rfl (inj a eq)
  · intro inj
    constructor
    · intro a d ne
      apply Set.disjoint_left.mpr
      rintro _ ⟨i,rfl⟩ ⟨k,e⟩
      exact ne (congrArg Prod.fst (inj e.symm))
    · intro a i k e
      exact congrArg Prod.snd (inj e)

/-- A supplied seed enumeration must represent the distinct initial shifts.
The identity of each supplied presentation is an explicit input premise. -/
theorem orbit_client (cyc : ∀ i, (P i).cyclic Set.univ) (f : Rule A)
    (Y : Set (Set (Line A))) (seeds : ι ≃ Y)
    (spec : ∀ a : Fin t, ∀ i, obj (a,i) = OrbitCancellation.forward f a.val (seeds i).val) :
    generationTest P b = true ↔
      (Pairwise fun a d : Fin t =>
        Disjoint (OrbitCancellation.forward f a.val '' Y) (OrbitCancellation.forward f d.val '' Y)) ∧
      ∀ a : Fin t, (OrbitCancellation.forward f a.val '' Y).ncard = Y.ncard := by
  let g := fun X : Set (Line A) => f.onLine '' X
  let e : Fin t × ι ≃ Fin t × Y := Equiv.prodCongr (Equiv.refl _) seeds
  have he : obj = OrbitCancellation.orbit g Y t ∘ e := by
    funext p
    rcases p with ⟨a,i⟩
    change obj (a,i) = (fun X : Set (Line A) => f.onLine '' X)^[a.val] (seeds i).val
    rw [OrbitCancellation.iterate_image,spec]
  have finiteY : Y.Finite := by
    have ran : Set.range (fun i => (seeds i).val) = Y := by
      ext X
      exact ⟨by rintro ⟨i,rfl⟩; exact (seeds i).property,
        fun h => ⟨seeds.symm ⟨X,h⟩,congrArg Subtype.val (seeds.apply_symm_apply ⟨X,h⟩)⟩⟩
    exact ran ▸ Set.finite_range _
  rw [generations_iff P b cyc, he]
  have transfer : Function.Injective (OrbitCancellation.orbit g Y t ∘ e) ↔
      Function.Injective (OrbitCancellation.orbit g Y t) := by
    constructor
    · intro h a d eq
      obtain ⟨x,rfl⟩ := e.surjective a
      obtain ⟨y,rfl⟩ := e.surjective d
      exact congrArg e (h eq)
    · exact fun h => h.comp e.injective
  rw [transfer]
  simpa only [g,OrbitCancellation.iterate_image] using OrbitCancellation.generations g Y t finiteY

end Generations

end P2A.LanguageDecision
