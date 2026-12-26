import P2A.TwoSidedLabels

/-!
# Windows of a directed multigraph

A width-`d` vertex is a named walk of length `d`, including both endpoints.
The window at scan time `s` begins with the original edge at `s`.
In particular the spatial site corresponding to its *last* edge is `-s-d`.
-/

namespace P2A.WindowGraph
open P2A.Core P2A.LabelCounts P2A.TwoSidedLabels

noncomputable section

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E]
  (G : Graph V E) {n : ℕ}

/-- Extensionality includes the start even if the edge sequence is empty. -/
theorem path_ext (p q : Path G n) (hs : p.1 = q.1)
    (he : ∀ i : Fin n, word G id p i = word G id q i) : p = q :=
  path_unique G id (fun _ _ _ h => h) p q hs (funext he)

def first (p : Path G (n+1)) : E := word G id p 0

theorem first_src (p : Path G (n+1)) : G.src (first G p) = p.1 :=
  (chain G p.2.2).1 0 rfl

/-- Drop the first edge. Its target survives as the new start. -/
def suffix (p : Path G (n+1)) : Path G n := by
  rcases p with ⟨x, y, p⟩
  cases p with
  | cons e q => exact ⟨G.dst e, y, q⟩

theorem suffix_start (p : Path G (n+1)) :
    (suffix G p).1 = G.dst (first G p) := by
  rcases p with ⟨x, y, p⟩
  cases p
  rfl

theorem suffix_end (p : Path G (n+1)) :
    (suffix G p).2.1 = p.2.1 := by
  rcases p with ⟨x, y, p⟩
  cases p
  rfl

theorem suffix_name (p : Path G (n+1)) (i : Fin n) :
    word G id (suffix G p) i = word G id p i.succ := by
  rcases p with ⟨x, y, p⟩
  cases p
  simp only [word, suffix, LabelCounts.read, Fin.cons_succ]
  rfl

/-- A named edge and the remaining path recover the whole nonempty path. -/
theorem first_suffix_ext (p q : Path G (n+1)) (he : first G p = first G q)
    (ht : suffix G p = suffix G q) : p = q := by
  apply path_ext G p q
  · rw [← first_src G p, ← first_src G q, he]
  intro i
  cases i using Fin.cases with
  | zero => exact he
  | succ j => rw [← suffix_name, ← suffix_name, ht]

def prepend (e : E) (p : Path G n) (h : G.dst e = p.1) : Path G (n+1) := by
  rcases p with ⟨x, y, q⟩
  change G.dst e = x at h
  subst x
  exact ⟨G.src e, y, .cons e q⟩

theorem first_prepend (e : E) (p : Path G n) (h : G.dst e = p.1) :
    first G (prepend G e p h) = e := by
  rcases p with ⟨x, y, q⟩
  change G.dst e = x at h
  subst x
  rfl

theorem suffix_prepend (e : E) (p : Path G n) (h : G.dst e = p.1) :
    suffix G (prepend G e p h) = p := by
  rcases p with ⟨x, y, q⟩
  change G.dst e = x at h
  subst x
  rfl

theorem prefix_exists (p : Path G (n+1)) :
    ∃ q : Path G n, q.1 = p.1 ∧
      ∀ i : Fin n, word G id q i = word G id p i.castSucc := by
  induction n with
  | zero => exact ⟨⟨p.1, p.1, .nil _⟩, rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q, hs, hi⟩ := ih (suffix G p)
    have h : G.dst (first G p) = q.1 := (hs.trans (suffix_start G p)).symm
    refine ⟨prepend G (first G p) q h, ?_, ?_⟩
    · rw [← first_src G (prepend G _ _ _), first_prepend, first_src]
    intro i
    cases i using Fin.cases with
    | zero => exact first_prepend G _ _ _
    | succ j =>
      rw [← suffix_name, suffix_prepend, hi, suffix_name]
      rfl

/-- Drop the last edge. The specification and path_ext determine this uniquely. -/
def initial (p : Path G (n+1)) : Path G n := (prefix_exists G p).choose

theorem prefix_start (p : Path G (n+1)) : (initial G p).1 = p.1 :=
  (prefix_exists G p).choose_spec.1

theorem prefix_name (p : Path G (n+1)) (i : Fin n) :
    word G id (initial G p) i = word G id p i.castSucc :=
  (prefix_exists G p).choose_spec.2 i

/-- Extract a named segment, with both boundary vertices fixed. -/
def slice (p : BiPath G) (s : ℤ) (m : ℕ) : Path G m :=
  ⟨G.src (p.val s), G.src (p.val (s+m)), (segment G p s m).choose⟩

theorem slice_name (p : BiPath G) (s : ℤ) (m : ℕ) (i : Fin m) :
    word G id (slice G p s m) i = p.val (s+i.val) :=
  (segment G p s m).choose_spec i

theorem slice_first (p : BiPath G) (s : ℤ) (m : ℕ) :
    first G (slice G p s (m+1)) = p.val s := by
  simp only [first, slice_name, Fin.val_zero, Nat.cast_zero, add_zero]

/-- Translation in scan time. -/
def shift (a : ℤ) (p : BiPath G) : BiPath G :=
  ⟨fun s => p.val (s+a), by
    intro s
    rw [p.property, show s+a+1 = s+1+a by omega]⟩

variable [DecidableEq V] (d : ℕ)
attribute [local instance] Walks.walkEnum

/-- Both finite types use the named-walk enumeration, with no quotient by endpoints. -/
def graph : Graph (Path G d) (Path G (d+1)) where
  src := initial G
  dst := suffix G

omit [DecidableEq V] in
/-- The edge starting at s ends at the vertex starting at s+1. -/
theorem overlap (p : BiPath G) (s : ℤ) :
    suffix G (slice G p s (d+1)) = initial G (slice G p (s+1) (d+1)) := by
  apply path_ext
  · rw [suffix_start, slice_first, p.property, prefix_start]
    rfl
  intro i
  rw [suffix_name, prefix_name, slice_name, slice_name]
  apply congrArg p.val
  change s + ((i.val + 1 : ℕ) : ℤ) = s + 1 + i.val
  omega

/-- Place a window at every integer scan time. -/
def slide (p : BiPath G) : BiPath (graph G d) :=
  ⟨fun s => slice G p s (d+1), overlap G d p⟩

/-- Read the first edge of each window, also when d = 0. -/
def project (x : BiPath (graph G d)) : BiPath G :=
  ⟨fun s => first G (x.val s), by
    intro s
    have h : suffix G (x.val s) = initial G (x.val (s+1)) := x.property s
    rw [← suffix_start, h, prefix_start, first_src]⟩

theorem slide_name (p : BiPath G) (s : ℤ) (i : Fin (d+1)) :
    word G id ((slide G d p).val s) i = p.val (s+i.val) :=
  slice_name G p s (d+1) i

theorem project_slide (p : BiPath G) : project G d (slide G d p) = p :=
  Subtype.ext (funext (fun s => slice_first G p s d))

/-- Consecutive incidence propagates a name at any offset back to offset zero. -/
theorem propagate (x : BiPath (graph G d)) (s : ℤ) (i : Fin (d+1)) :
    word G id (x.val s) i = (project G d x).val (s+i.val) := by
  rcases i with ⟨i, hi⟩
  induction i generalizing s with
  | zero =>
    simp only [Nat.cast_zero, add_zero]
    rfl
  | succ i ih =>
    let j : Fin d := ⟨i, by omega⟩
    have h : suffix G (x.val s) = initial G (x.val (s+1)) := x.property s
    change word G id (x.val s) j.succ = _
    rw [← suffix_name, h, prefix_name]
    have t : word G id (x.val (s+1)) j.castSucc =
        (project G d x).val (s+1+(i : ℤ)) := ih (s+1) (by omega)
    rw [t]
    apply congrArg (project G d x).val
    change s + 1 + i = s + ((i + 1 : ℕ) : ℤ)
    omega

theorem slide_project (x : BiPath (graph G d)) : slide G d (project G d x) = x := by
  apply Subtype.ext
  funext s
  apply path_ext
  · exact first_src G (x.val s)
  intro i
  rw [slide_name, propagate G d x]

def biEquiv : BiPath G ≃ BiPath (graph G d) where
  toFun := slide G d
  invFun := project G d
  left_inv := project_slide G d
  right_inv := slide_project G d

theorem slide_shift (a : ℤ) (p : BiPath G) :
    slide G d (shift G a p) = shift (graph G d) a (slide G d p) := by
  apply Subtype.ext
  funext s
  apply path_ext
  · rfl
  intro i
  change word G id ((slide G d (shift G a p)).val s) i =
    word G id ((slide G d p).val (s+a)) i
  rw [slide_name, slide_name]
  exact congrArg p.val (show s + (i.val : ℤ) + a = s + a + i.val by omega)

/-! ## Finite paths, including paths that have no two-sided extension -/

local notation "H" => graph G d

/-- Assemble the first name of each step followed by the entire final vertex.
Writing the length as d+n makes the cons recursion definitionally typed. -/
def assemble : (m : ℕ) → (p : Path H m) →
    {q : Path G (d+m) // q.1 = p.1.1 ∧ q.2.1 = p.2.1.2.1}
  | 0, p => ⟨p.1, rfl, by
      have h : p.1 = p.2.1 := (Walks.zeroEquiv H p.1 p.2.1 p.2.2).property
      exact congrArg (fun z : Path G d => z.2.1) h⟩
  | m+1, p =>
    let e := first H p
    let r := assemble m (suffix H p)
    have h : G.dst (first G e) = r.val.1 := by
      rw [r.property.1, suffix_start]
      exact (suffix_start G e).symm
    ⟨prepend G (first G e) r.val h, by
      rw [← first_src G (prepend G _ _ _), first_prepend, first_src G e,
        ← prefix_start G e]
      exact congrArg Sigma.fst (first_src H p), by
      rw [← suffix_end G (prepend G _ _ _), suffix_prepend, r.property.2, suffix_end]⟩

def flatten (p : Path H n) : Path G (d+n) := (assemble G d n p).val

theorem flatten_zero (p : Path H 0) : flatten G d p = p.1 := by
  simp only [flatten, assemble]

theorem flatten_first (p : Path H (n+1)) :
    first G (n := d+n) (flatten G d p) = first G (first H p) := by
  simp only [flatten, assemble, first_prepend]

theorem flatten_suffix (p : Path H (n+1)) :
    suffix G (n := d+n) (flatten G d p) = flatten G d (suffix H p) := by
  simp only [flatten, assemble, suffix_prepend]

/-- The tail recovers the entire destination window. Together with the first
named edge this determines the first window, even for parallel edges. -/
theorem flatten_injective : Function.Injective (flatten G d (n := n)) := by
  induction n with
  | zero =>
    rintro ⟨x, y, p⟩ ⟨x', y', q⟩ h
    cases p
    cases q
    rw [flatten_zero, flatten_zero] at h
    change x = x' at h
    subst x'
    rfl
  | succ n ih =>
    intro p q h
    have ht := congrArg (suffix G (n := d+n)) h
    rw [flatten_suffix, flatten_suffix] at ht
    have hr := ih ht
    apply first_suffix_ext H p q _ hr
    have he := congrArg (first G (n := d+n)) h
    rw [flatten_first, flatten_first] at he
    apply first_suffix_ext G _ _ he
    change (H).dst (first H p) = (H).dst (first H q)
    rw [← suffix_start, ← suffix_start, hr]

/-- Change only the length index of a path. -/
def resize {m : ℕ} (h : n = m) : Path G n ≃ Path G m :=
  Equiv.cast (congrArg (Path G) h)

omit [DecidableEq V] in
theorem resize_spec {m : ℕ} (h : n = m) (p : Path G n) :
    (resize G h p).1 = p.1 ∧ (resize G h p).2.1 = p.2.1 ∧
    ∀ i : Fin m, word G id (resize G h p) i = word G id p (Fin.cast h.symm i) := by
  subst m
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-- An embedding of all n-step window paths into named (n+d)-step paths. -/
def encode : Path H n ↪ Path G (n+d) where
  toFun p := resize G (Nat.add_comm d n) (flatten G d p)
  inj' := (resize G (Nat.add_comm d n)).injective.comp (flatten_injective G d)

theorem encode_endpoints (p : Path H n) :
    (encode G d p).1 = p.1.1 ∧ (encode G d p).2.1 = p.2.1.2.1 := by
  have h := resize_spec G (Nat.add_comm d n) (flatten G d p)
  exact ⟨h.1.trans (assemble G d n p).property.1, h.2.1.trans (assemble G d n p).property.2⟩

/-- The output begins with one edge from each successive window. -/
theorem flatten_steps (p : Path H n) (i : Fin n) :
    word G id (flatten G d p) (⟨i.val, by omega⟩ : Fin (d+n)) = first G (word H id p i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact flatten_first G d p
    | succ i =>
      let j : Fin (d+n) := ⟨i.val, by omega⟩
      change word G id (flatten G d p) j.succ = _
      rw [← suffix_name, flatten_suffix, ← suffix_name H]
      exact ih (suffix H p) i

/-- All names in the terminal window survive, even if n = 0. -/
theorem flatten_last (p : Path H n) (i : Fin d) :
    word G id (flatten G d p) (⟨n+i.val, by omega⟩ : Fin (d+n)) = word G id p.2.1 i := by
  induction n with
  | zero =>
    have h : p.1 = p.2.1 := (Walks.zeroEquiv H p.1 p.2.1 p.2.2).property
    rw [flatten_zero]
    refine (congrArg (fun z : Path G d => word G id z ⟨0+i.val, show 0+i.val < d by omega⟩) h).trans ?_
    exact congrArg (word G id p.2.1) (Fin.ext (Nat.zero_add _))
  | succ n ih =>
    let j : Fin (d+n) := ⟨n+i.val, by omega⟩
    have hj : (⟨n+1+i.val, by omega⟩ : Fin (d+(n+1))) = j.succ :=
      Fin.ext (show n+1+i.val = n+i.val+1 by omega)
    rw [hj, ← suffix_name, flatten_suffix, ← suffix_end H p]
    exact ih (suffix H p)

theorem encode_word (p : Path H n) :
    word G id (encode G d p) =
      Fin.append (word H (first G) p) (word G id p.2.1) := by
  funext i
  change word G id (resize G (Nat.add_comm d n) (flatten G d p)) i = _
  rw [(resize_spec G (Nat.add_comm d n) (flatten G d p)).2.2]
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact (flatten_steps G d p i).trans (read_names H (first G) p.2.2 i).symm
  | right i =>
    rw [Fin.append_right]
    exact flatten_last G d p i

/-- The first d names recover the initial vertex's walk. Its starting point
is supplied separately by encode_endpoints, essential for d = 0. -/
theorem flatten_prefix (p : Path H n) (j : Fin d) :
    word G id (flatten G d p) (j.castAdd n) = word G id p.1 j := by
  induction n generalizing j with
  | zero =>
    rw [flatten_zero]
    rfl
  | succ n ih =>
    have hs : initial G (first H p) = p.1 := first_src H p
    refine Eq.trans ?_ (congrArg (fun z : Path G d => word G id z j) hs)
    change _ = word G id (initial G (first H p)) j
    rw [prefix_name]
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => exact flatten_first G d p
    | succ k =>
      let i : Fin d := ⟨k, by omega⟩
      change word G id (flatten G d p) (i.castAdd n).succ = word G id (first H p) i.succ
      rw [← suffix_name, flatten_suffix, ← suffix_name]
      have hd : (suffix H p).1 = suffix G (first H p) := suffix_start H p
      exact (ih (suffix H p) i).trans (congrArg (fun z : Path G d => word G id z i) hd)

theorem flatten_window (p : Path H n) (i : Fin n) (j : Fin (d+1)) :
    word G id (flatten G d p) (⟨i.val+j.val, by omega⟩ : Fin (d+n)) =
      word G id (word H id p i) j := by
  induction n generalizing j with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact flatten_first G d p
      | succ j =>
        have he : (⟨(0 : Fin (n+1)).val+j.succ.val, by simp; omega⟩ : Fin (d+(n+1))) =
            (j.castAdd n).succ := Fin.ext (Nat.zero_add _)
        rw [he, ← suffix_name, flatten_suffix, ← suffix_name]
        have hd : (suffix H p).1 = suffix G (first H p) := suffix_start H p
        exact (flatten_prefix G d (suffix H p) j).trans
          (congrArg (fun z : Path G d => word G id z j) hd)
    | succ i =>
      let k : Fin (d+n) := ⟨i.val+j.val, by omega⟩
      have he : (⟨i.succ.val+j.val, by simp only [Fin.val_succ]; omega⟩ : Fin (d+(n+1))) =
          k.succ := Fin.ext (show i.val+1+j.val = i.val+j.val+1 by omega)
      rw [he, ← suffix_name, flatten_suffix, ← suffix_name H]
      exact ih (suffix H p) i j

/-- Every window reappears at exactly its original offset, edge for edge. -/
theorem encode_window (p : Path H n) (i : Fin n) (j : Fin (d+1)) :
    word G id (encode G d p) (⟨i.val+j.val, by omega⟩ : Fin (n+d)) =
      word G id (word H id p i) j :=
  ((resize_spec G (Nat.add_comm d n) (flatten G d p)).2.2
    (⟨i.val+j.val, by omega⟩ : Fin (n+d))).trans (flatten_window G d p i j)

end
end P2A.WindowGraph
