import P2A.BudgetWalk

/-! # Lists of positions and budgeted walks

A route stores the initial pair separately, so its tail lists exactly the
remaining visits. Its end is specified even in the singleton case.
-/

namespace P2A.PositionWalk
open P2A.BudgetWalk
universe u
variable {V : Type u} (L : V → V → ℕ → Prop) (w : V → V → Option ℕ)

/-- A cost table records attained minima and covers every link. -/
def Minimum : Prop :=
  (∀ a b c, w a b = some c → L a b c) ∧
  ∀ a b g, L a b g → ∃ c, w a b = some c ∧ c ≤ g

def Step (x y : ℕ × V) : Prop :=
  x.1 ≤ y.1 ∧ L x.2 y.2 (y.1 - x.1)

/-- Adjacent visits satisfy Step. No other edges are required. -/
def Route (z : ℕ × V) : ℕ × V → List (ℕ × V) → Prop
  | x, [] => x = z
  | x, y :: ys => Step L x y ∧ Route z y ys

/-- All coordinates are in the closed natural interval from zero to T. -/
def Score (a : V) (T n : ℕ) : Prop :=
  ∃ x xs j, Route L (j,a) x xs ∧ (x :: xs).length = n ∧
    ∀ y ∈ x :: xs, y.1 ≤ T

theorem bounds {z x : ℕ × V} {xs : List (ℕ × V)} (h : Route L z x xs) :
    z ∈ x :: xs ∧ x.1 ≤ z.1 ∧ ∀ y ∈ x :: xs, y.1 ≤ z.1 := by
  induction xs generalizing x with
  | nil =>
    change x = z at h
    subst x
    simp
  | cons y ys ih =>
    change Step L x y ∧ Route L z y ys at h
    obtain ⟨last,le,all⟩ := ih h.2
    have top := h.1.1.trans le
    refine ⟨List.mem_cons_of_mem _ last,top,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | inside
    · exact top
    · exact all p inside

theorem extend {x y z : ℕ × V} {xs : List (ℕ × V)}
    (h : Route L y x xs) (e : Step L y z) :
    Route L z x (xs ++ [z]) := by
  induction xs generalizing x with
  | nil =>
    change x = y at h
    subst x
    exact ⟨e,rfl⟩
  | cons a as ih =>
    change Step L x a ∧ Route L y a as at h
    exact ⟨h.1,ih h.2⟩

/-- Extend a given prefix walk through the list, charging at most the
displacement. The prefix already counted the head. -/
theorem compress (m : Minimum L w) {x z : ℕ × V} {xs : List (ℕ × V)}
    (h : Route L z x xs) {s : V} {q n : ℕ} (p : Walk w s x.2 q n) :
    ∃ r, Walk w s z.2 r (n + xs.length) ∧ x.1 + r ≤ q + z.1 := by
  induction xs generalizing x q n with
  | nil =>
    change x = z at h
    subst x
    exact ⟨q,p,by omega⟩
  | cons y ys ih =>
    change Step L x y ∧ Route L z y ys at h
    obtain ⟨c,edge,small⟩ := m.2 _ _ _ h.1.2
    obtain ⟨r,path,le⟩ := ih h.2 (.snoc p edge)
    have ordered := h.1.1
    refine ⟨r,?_,by omega⟩
    rw [List.length_cons, show n + (ys.length + 1) = n+1+ys.length by omega]
    exact path

/-- An exact realization ends at the accumulated cost. -/
theorem realize (m : Minimum L w) {s a : V} {q n : ℕ} (p : Walk w s a q n) :
    ∃ xs, Route L (q,a) (0,s) xs ∧ xs.length + 1 = n := by
  induction p with
  | single => exact ⟨[],rfl,rfl⟩
  | @snoc b a q n c prev edge ih =>
    obtain ⟨xs,h,len⟩ := ih
    have e : Step L (q,b) (q+c,a) :=
      ⟨Nat.le_add_right _ _,by simpa using m.1 b a c edge⟩
    exact ⟨xs ++ [(q+c,a)],extend L h e,by simp [len]⟩

/-- Equality of attainable scores, separately at each end type. -/
theorem correspondence (m : Minimum L w) (a : V) (T n : ℕ) :
    Score L a T n ↔ Feasible w a T n := by
  constructor
  · rintro ⟨x,xs,j,h,rfl,all⟩
    obtain ⟨q,p,le⟩ := compress L w m h (.single (s := x.2))
    have top : j ≤ T := all _ (bounds L h).1
    change x.1 + q ≤ 0 + j at le
    refine ⟨x.2,q,?_,by omega⟩
    rw [List.length_cons,Nat.add_comm xs.length 1]
    exact p
  · rintro ⟨s,q,p,le⟩
    obtain ⟨xs,h,len⟩ := realize L w m p
    exact ⟨(0,s),xs,q,h,len,fun y hy => ((bounds L h).2.2 y hy).trans le⟩

/-! ## Minimum costs -/

noncomputable def cost (a b : V) : Option ℕ := by
  classical
  exact if h : ∃ g, L a b g then some (Nat.find h) else none

theorem absent (a b : V) : cost L a b = none ↔ ∀ g, ¬ L a b g := by
  classical
  unfold cost
  split
  · rename_i h
    obtain ⟨g,hg⟩ := h
    exact ⟨by simp,fun no => (no g hg).elim⟩
  · rename_i h
    exact ⟨fun _ g hg => h ⟨g,hg⟩,fun _ => rfl⟩

theorem minimum : Minimum L (cost L) := by
  classical
  constructor
  · intro a b c e
    unfold cost at e
    split at e
    · rename_i h
      exact Option.some.inj e ▸ Nat.find_spec h
    · contradiction
  · intro a b g hg
    have h : ∃ n, L a b n := ⟨g,hg⟩
    exact ⟨Nat.find h,by unfold cost; rw [dif_pos h],Nat.find_min' h hg⟩

theorem exact_cost (a b : V) (c : ℕ) :
    cost L a b = some c ↔ L a b c ∧ ∀ g, L a b g → c ≤ g := by
  constructor
  · intro e
    refine ⟨(minimum L).1 _ _ _ e,?_⟩
    intro g h
    obtain ⟨d,ed,le⟩ := (minimum L).2 _ _ _ h
    exact (Option.some.inj (ed.symm.trans e)) ▸ le
  · rintro ⟨h,least⟩
    obtain ⟨d,ed,le⟩ := (minimum L).2 _ _ _ h
    exact ed.trans (congrArg some (Nat.le_antisymm le (least d ((minimum L).1 _ _ _ ed))))

theorem free (a b : V) : cost L a b = some 0 ↔ L a b 0 :=
  (exact_cost L a b 0).trans ⟨And.left,fun h => ⟨h,fun _ _ => Nat.zero_le _⟩⟩

/-! ## Ranking free edges -/

def StrictZero : Prop :=
  (∀ a, ¬ L a a 0) ∧ ∀ a b c, L a b 0 → L b c 0 → L a c 0

variable [Fintype V]

noncomputable def predSet (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b => L b a 0)

theorem mem_pred (b a : V) : b ∈ predSet L a ↔ L b a 0 := by
  classical
  simp [predSet]

noncomputable def rank (h : StrictZero L) (a : V) : Fin (Fintype.card V) :=
  ⟨(predSet L a).card,by
    change (predSet L a).card < (Finset.univ : Finset V).card
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _,?_⟩
    intro sub
    exact h.1 a ((mem_pred L a a).mp (sub (Finset.mem_univ a)))⟩

theorem ranked (h : StrictZero L) : Ranked (cost L) (rank L h) := by
  intro a b e
  have ab := (free L a b).mp e
  change (predSet L a).card < (predSet L b).card
  apply Finset.card_lt_card
  constructor
  · intro x hx
    exact (mem_pred L x b).mpr (h.2 x a b ((mem_pred L x a).mp hx) ab)
  · intro sub
    exact h.1 a ((mem_pred L a a).mp (sub ((mem_pred L a b).mpr ab)))

/-! ## Attainment, including specified itineraries -/

/-- Keep the entire type itinerary when a particular walk is specified. -/
def Priced (a : V) : V → List V → ℕ → Prop
  | s, [], q => s = a ∧ q = 0
  | s, b :: bs, q => ∃ c r, cost L s b = some c ∧ q = c+r ∧ Priced a b bs r

theorem schedule {s a : V} {bs : List V} {q : ℕ}
    (h : Priced L a s bs q) (i : ℕ) :
    ∃ xs, Route L (i+q,a) (i,s) xs ∧ xs.map Prod.snd = bs := by
  induction bs generalizing s q i with
  | nil =>
    change s = a ∧ q = 0 at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],rfl,rfl⟩
  | cons b bs ih =>
    change ∃ c r, cost L s b = some c ∧ q = c+r ∧ Priced L a b bs r at h
    obtain ⟨c,r,e,rfl,rest⟩ := h
    obtain ⟨xs,hx,map⟩ := ih rest (i+c)
    rw [← Nat.add_assoc]
    have step : Step L (i,s) (i+c,b) :=
      ⟨Nat.le_add_right _ _,by simpa using (minimum L).1 s b c e⟩
    exact ⟨(i+c,b) :: xs,⟨step,hx⟩,by simp [map]⟩

variable [Nonempty V]

theorem maximum (h : StrictZero L) (T : ℕ) :
    (∃ a, Score L a T (B (cost L) T)) ∧
    ∀ a n, Score L a T n → n ≤ B (cost L) T := by
  have glob := global_spec (cost L) (rank L h) (ranked L h) T
  obtain ⟨a,_,ok⟩ := glob.1
  refine ⟨⟨a,(correspondence L _ (minimum L) a T _).mpr ok⟩,?_⟩
  intro b n score
  have feasible := (correspondence L _ (minimum L) b T n).mp score
  exact ((end_spec (cost L) (rank L h) (ranked L h) b T).2 n feasible).trans (glob.2 b)

/-- Any optimizing walk admits a realization at zero, with its own end,
exact total and score. The last conjunct compares with all other lists. -/
theorem optimal (h : StrictZero L) {s a : V} {q T : ℕ}
    (p : Walk (cost L) s a q (B (cost L) T)) (le : q ≤ T) :
    ∃ xs, Route L (q,a) (0,s) xs ∧ xs.length + 1 = B (cost L) T ∧
      (∀ y ∈ (0,s) :: xs, y.1 ≤ T) ∧ ∀ b n, Score L b T n → n ≤ xs.length + 1 := by
  obtain ⟨xs,r,len⟩ := realize L _ (minimum L) p
  exact ⟨xs,r,len,fun y hy => ((bounds L r).2.2 y hy).trans le,
    fun b n sc => ((maximum L h T).2 b n sc).trans len.ge⟩

theorem optimal_itinerary (h : StrictZero L) {s a : V} {bs : List V} {q T : ℕ}
    (p : Priced L a s bs q) (le : q ≤ T) (best : bs.length + 1 = B (cost L) T) :
    ∃ xs, Route L (q,a) (0,s) xs ∧ xs.map Prod.snd = bs ∧
      (∀ y ∈ (0,s) :: xs, y.1 ≤ T) ∧ ∀ b n, Score L b T n → n ≤ xs.length + 1 := by
  obtain ⟨xs,r,map⟩ := schedule L p 0
  rw [Nat.zero_add] at r
  have len : xs.length + 1 = B (cost L) T := by
    rw [← best,← map,List.length_map]
  exact ⟨xs,r,map,fun y hy => ((bounds L r).2.2 y hy).trans le,
    fun b n sc => ((maximum L h T).2 b n sc).trans len.ge⟩

/-! ## Links between all visits -/

def Adds : Prop :=
  ∀ a b c i j, L a b i → L b c j → L a c (i+j)

theorem trans_step (add : Adds L) {x y z : ℕ × V}
    (xy : Step L x y) (yz : Step L y z) : Step L x z := by
  obtain ⟨le,h⟩ := xy
  obtain ⟨le',k⟩ := yz
  refine ⟨le.trans le',?_⟩
  rw [show z.1 - x.1 = y.1 - x.1 + (z.1 - y.1) by omega]
  exact add _ _ _ _ _ h k

theorem pairwise (add : Adds L) {x z : ℕ × V} {xs : List (ℕ × V)}
    (h : Route L z x xs) : (x :: xs).Pairwise (Step L) := by
  induction xs generalizing x with
  | nil => exact .cons (by simp) .nil
  | cons a as ih =>
    change Step L x a ∧ Route L z a as at h
    have tail := ih h.2
    refine .cons ?_ tail
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact h.1
    · exact trans_step L add h.1 ((List.pairwise_cons.mp tail).1 y mem)

/-- The self-link exclusion is needed only at zero. -/
theorem nodup (add : Adds L) (no : ∀ a, ¬ L a a 0)
    {x z : ℕ × V} {xs : List (ℕ × V)} (h : Route L z x xs) :
    (x :: xs).Nodup := by
  apply (pairwise L add h).imp
  intro p q e eq
  subst q
  exact no p.2 (by simpa using e.2)

end P2A.PositionWalk
