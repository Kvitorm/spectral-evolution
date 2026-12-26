import P2A.TwoSidedLabels

open P2A.Core P2A.Walks P2A.LabelCounts P2A.TwoSidedLabels
open Filter
open scoped Topology

/-! Synchronous products on named edges. Both coordinates retain the same clock. -/
namespace P2A.SynchronousLabels

universe u v w z t

variable {V : Type u} {E : Type v} {W : Type w} {F : Type z} {A : Type t}
    [Fintype V] [Fintype E] [Fintype W] [Fintype F] [DecidableEq A]
    (G : Graph V E) (H : Graph W F) (f : E → A) (g : F → A)

def sync : Graph (V × W) {e : E × F // f e.1 = g e.2} where
  src e := (G.src e.val.1, H.src e.val.2)
  dst e := (G.dst e.val.1, H.dst e.val.2)

def common (e : {e : E × F // f e.1 = g e.2}) : A := f e.val.1

local notation "S" => sync G H f g
local notation "L" => common f g

def firstWalk : {x y : V × W} → {n : ℕ} → (S).Walk x y n → G.Walk x.1 y.1 n
  | _, _, _, .nil x => .nil x.1
  | _, _, _, .cons e p => .cons e.val.1 (firstWalk p)

def secondWalk : {x y : V × W} → {n : ℕ} → (S).Walk x y n → H.Walk x.2 y.2 n
  | _, _, _, .nil x => .nil x.2
  | _, _, _, .cons e p => .cons e.val.2 (secondWalk p)

local notation "p₁" => firstWalk G H f g
local notation "p₂" => secondWalk G H f g

theorem read_both {x y : V × W} {n : ℕ} (p : (S).Walk x y n) :
    read G f (p₁ p) = read S L p ∧ read H g (p₂ p) = read S L p := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons e p ih =>
    simp only [firstWalk, secondWalk, LabelCounts.read, common, ih.1, ih.2, e.property, and_self]

theorem recover_names {x y : V × W} {n : ℕ} (p : (S).Walk x y n) (i : Fin n) :
    (read S id p i).val = (read G id (p₁ p) i, read H id (p₂ p) i) := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons e p ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simpa only [firstWalk, secondWalk, LabelCounts.read, Fin.cons_succ] using ih j

theorem walk_inj {x y : V × W} {n : ℕ} (p q : (S).Walk x y n)
    (h₁ : p₁ p = p₁ q) (h₂ : p₂ p = p₂ q) : p = q := by
  have h : read S id p = read S id q := by
    funext i
    apply Subtype.ext
    rw [recover_names, recover_names, h₁, h₂]
  exact eq_of_heq (walk_unique S id (fun _ _ _ e => e) p q rfl h).2

theorem lift_unique {i j : V} {a b : W} {n : ℕ}
    (p : G.Walk i j n) (q : H.Walk a b n) (h : read G f p = read H g q) :
    ∃! w : (S).Walk (i,a) (j,b) n, p₁ w = p ∧ p₂ w = q := by
  induction p generalizing a b with
  | nil i =>
    cases q with
    | nil a =>
      exact ⟨.nil (i,a), ⟨rfl, rfl⟩, fun w hw => walk_inj G H f g w (.nil (i,a)) hw.1 hw.2⟩
  | @cons j n e p ih =>
    cases q with
    | @cons b _ d q =>
      have eq : (f e, read G f p) = (g d, read H g q) :=
        (Fin.consEquiv (fun _ : Fin (n+1) => A)).injective h
      obtain ⟨he, ht⟩ := Prod.mk.inj eq
      obtain ⟨w, ⟨h₁, h₂⟩, _⟩ := ih q ht
      let u : (S).Walk (G.src e, H.src d) (j, b) (n+1) := Graph.Walk.cons (G := S) ⟨(e,d), he⟩ w
      have l : p₁ u = .cons e p := by simp only [u, firstWalk, h₁]
      have r : p₂ u = .cons d q := by simp only [u, secondWalk, h₂]
      exact ⟨u, ⟨l,r⟩, fun v hv =>
        walk_inj G H f g v u (hv.1.trans l.symm) (hv.2.trans r.symm)⟩

theorem intersection :
    presented S L = presented G f ∩ presented H g := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    let a : BiPath G := ⟨fun k => (p.val k).val.1, fun k => congrArg Prod.fst (p.property k)⟩
    let b : BiPath H := ⟨fun k => (p.val k).val.2, fun k => congrArg Prod.snd (p.property k)⟩
    exact ⟨⟨a, rfl⟩, ⟨b, funext fun i => (p.val (-i)).property.symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have he (k : ℤ) : f (a.val k) = g (b.val k) := by
      simpa only [spatial, neg_neg] using congrFun (ha.trans hb.symm) (-k)
    let p : BiPath S := ⟨fun k => ⟨(a.val k, b.val k), he k⟩,
      fun k => Prod.ext (a.property k) (b.property k)⟩
    exact ⟨p, ha⟩

def splitPath {n : ℕ} (p : LabelCounts.Path S n) :
    LabelCounts.Path G n × LabelCounts.Path H n :=
  (⟨p.1.1, p.2.1.1, p₁ p.2.2⟩, ⟨p.1.2, p.2.1.2, p₂ p.2.2⟩)

theorem split_injective (n : ℕ) : Function.Injective (splitPath G H f g (n := n)) := by
  intro p q he
  have l := congrArg Prod.fst he
  have r := congrArg Prod.snd he
  apply path_unique S id (fun _ _ _ h => h)
  · exact Prod.ext (congrArg (fun v => v.1) l) (congrArg (fun v => v.1) r)
  · funext i
    apply Subtype.ext
    unfold word
    rw [recover_names, recover_names]
    exact Prod.ext (congrArg (fun v => word G id v i) l)
      (congrArg (fun v => word H id v i) r)

variable [DecidableEq V] [DecidableEq W]
attribute [local instance] P2A.Walks.walkEnum

theorem finite_intersection (n : ℕ) :
    language S L n = language G f n ∩ language H g n := by
  ext a
  rw [Finset.mem_inter, mem_language, mem_language, mem_language]
  constructor
  · rintro ⟨p, rfl⟩
    have h := read_both G H f g p.2.2
    exact ⟨⟨(splitPath G H f g p).1, h.1⟩, ⟨(splitPath G H f g p).2, h.2⟩⟩
  · rintro ⟨⟨⟨i,j,p⟩, h⟩, ⟨⟨a,b,q⟩, h'⟩⟩
    obtain ⟨u, ⟨l, _⟩, _⟩ := lift_unique G H f g p q (h.trans h'.symm)
    refine ⟨⟨(i,a),(j,b),u⟩, ?_⟩
    exact (read_both G H f g u).1.symm.trans ((congrArg (read G f) l).trans h)

theorem product_bound {B C : ℕ} (hf : BoundedBy G f B) (hg : BoundedBy H g C) :
    BoundedBy S L (B * C) := by
  intro n a
  refine le_trans ?_ (Nat.mul_le_mul (hf n a) (hg n a))
  unfold LabelCounts.multiplicity
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (splitPath G H f g) ?_ (split_injective G H f g n).injOn
  intro p hp
  have eq := (Finset.mem_filter.mp hp).2
  have h := read_both G H f g p.2.2
  exact Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.trans eq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.trans eq⟩⟩

local notation "rad[" M "]" =>
  ENNReal.toReal (spectralRadius ℂ (RingHom.mapMatrix (Nat.castRingHom ℂ) M))

/-- Equality of finite path languages suffices. No connectivity of the
product is used in the path-count growth theorem. -/
theorem finite_radius {B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (hf : BoundedBy G f B) (hg : BoundedBy H g C)
    (same : ∀ n, language G f n = language H g n) :
    rad[(S).adj] = rad[G.adj] := by
  have eq (n : ℕ) : LabelCounts.count S L n = LabelCounts.count G f n := by
    unfold LabelCounts.count
    rw [finite_intersection, ← same n, Finset.inter_self]
  have p := count_root S L (Nat.mul_pos hb hc) (product_bound G H f g hf hg)
  simp only [eq] at p
  exact tendsto_nhds_unique p (count_root G f hb hf)

/-- Use the two cyclic extensions only on the factors. -/
theorem cyclic_radius {D : Set V} {U : Set W}
    [DecidablePred (· ∈ D)] [DecidablePred (· ∈ U)]
    (hD : G.cyclic D) (hU : H.cyclic U)
    (a : {e : E // G.src e ∈ D ∧ G.dst e ∈ D} → A)
    (b : {e : F // H.src e ∈ U ∧ H.dst e ∈ U} → A)
    {B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (ha : BoundedBy (G.induced D) a B) (hb' : BoundedBy (H.induced U) b C)
    (same : presented (G.induced D) a = presented (H.induced U) b)
    {ρ : ℝ} (hρ : rad[(G.induced D).adj] = ρ) :
    rad[(sync (G.induced D) (H.induced U) a b).adj] = ρ := by
  refine Eq.trans (finite_radius _ _ a b hb hc ha hb' ?_) hρ
  intro n
  apply Finset.image_injective (reverseWord_involutive (A := A) (k := ⟨n⟩)).injective
  apply Finset.coe_injective
  rw [← blocks_eq G hD a n, ← blocks_eq H hU b n]
  simp only [blocks, same]

/-- Both the origin and the width are marked. The word is in spatial order. -/
def closedWords (n : ℕ) : Finset (Word A ⟨n⟩) :=
  Finset.univ.image fun p : Σ x, G.Walk x x n => reverseWord (read G f p.2)

theorem mem_closed {n : ℕ} (w : Word A ⟨n⟩) :
    w ∈ closedWords G f n ↔ ∃ x, ∃ p : G.Walk x x n, reverseWord (read G f p) = w := by
  simp [closedWords]

theorem closed_intersection (n : ℕ) :
    closedWords S L n = closedWords G f n ∩ closedWords H g n := by
  ext w
  rw [Finset.mem_inter, mem_closed, mem_closed, mem_closed]
  constructor
  · rintro ⟨x, p, rfl⟩
    obtain ⟨h₁, h₂⟩ := read_both G H f g p
    exact ⟨⟨x.1, p₁ p, congrArg reverseWord h₁⟩, ⟨x.2, p₂ p, congrArg reverseWord h₂⟩⟩
  · rintro ⟨⟨x, p, h₁⟩, ⟨y, q, h₂⟩⟩
    obtain ⟨w, ⟨left, _⟩, _⟩ :=
      lift_unique G H f g p q (reverseWord_involutive.injective (h₁.trans h₂.symm))
    refine ⟨(x,y), w, ?_⟩
    rw [← (read_both G H f g w).1, left]
    exact h₁

/-- Count marked closed paths by adjacency trace. Each fiber embeds
into the full path fiber of the reversed word. -/
theorem trace_bound {B : ℕ} (hf : BoundedBy G f B) (n : ℕ) :
    Matrix.trace (G.adj ^ n) ≤ B * (closedWords G f n).card := by
  let u := fun p : Σ x, G.Walk x x n => reverseWord (read G f p.2)
  let incl := fun p : Σ x, G.Walk x x n => (⟨p.1, p.1, p.2⟩ : LabelCounts.Path G n)
  have inj : Function.Injective incl := by
    rintro ⟨x,p⟩ ⟨y,q⟩ h
    have e : x = y := congrArg (fun t => t.1) h
    subst y
    have he := Sigma.mk.inj h
    have ee : (⟨x,p⟩ : Σ z, G.Walk x z n) = ⟨x,q⟩ := eq_of_heq he.2
    have ep : p = q := eq_of_heq (Sigma.mk.inj ee).2
    rw [ep]
  have fiber (a : Word A ⟨n⟩) :
      (Finset.univ.filter fun p => u p = a).card ≤ B := by
    refine le_trans ?_ (hf n (reverseWord a))
    unfold LabelCounts.multiplicity
    refine Finset.card_le_card_of_injOn incl ?_ inj.injOn
    intro p hp
    have h : reverseWord (read G f p.2) = a := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (reverseWord_involutive (read G f p.2)).symm.trans (congrArg reverseWord h)⟩
  rw [trace_pow, ← Finset.card_univ, Finset.card_eq_sum_card_image u]
  calc
    _ ≤ ∑ _a ∈ closedWords G f n, B := Finset.sum_le_sum fun a _ => fiber a
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem large_multiples {B C : ℕ} (hb : 0 < B) (hc : 0 < C)
    (hf : BoundedBy G f B) (hg : BoundedBy H g C)
    {c ρ : ℝ} (pos : 0 < c) {p N : ℕ} (_hp : 0 < p)
    (lower : ∀ n : ℕ, N ≤ n → p ∣ n → c * ρ ^ n ≤ (↑(Matrix.trace ((S).adj ^ n) : ℕ) : ℝ)) :
    0 < c / ((B : ℝ) * C) ∧
    ∀ n : ℕ, N ≤ n → p ∣ n → c / ((B : ℝ) * C) * ρ ^ n ≤
      ((closedWords G f n ∩ closedWords H g n).card : ℝ) := by
  have bp : 0 < (B : ℝ) * C := mul_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hc)
  refine ⟨div_pos pos bp, ?_⟩
  intro n hn hd
  have b := trace_bound S L (product_bound G H f g hf hg) n
  rw [closed_intersection] at b
  have cast := (Nat.cast_le (α := ℝ)).mpr b
  rw [Nat.cast_mul, Nat.cast_mul] at cast
  rw [div_mul_eq_mul_div, div_le_iff₀ bp, mul_comm _ ((B : ℝ) * C)]
  exact (lower n hn hd).trans cast

end P2A.SynchronousLabels
