import P2A.WindowGraph
import P2A.SoficPresentation

/-! Cyclicity of higher-block graphs. Windows follow the graph in scan order.
Each edge of a window records its name, even between parallel endpoints. -/
namespace P2A.WindowCyclic
open P2A.Core P2A.LabelCounts P2A.WindowGraph
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- Positive connections give both parts of cyclicity, provided a vertex exists. -/
theorem cyclic_of_positive (ne : Nonempty V)
    (conn : ∀ x y : V, ∃ n : ℕ, 0 < n ∧ Nonempty (G.Walk x y n)) :
    G.cyclic Set.univ := by
  obtain ⟨x⟩ := ne
  have reach (a b : V) : G.reach a b := by
    obtain ⟨n,_,p⟩ := conn a b
    exact ⟨n,p⟩
  refine ⟨⟨x, Set.ext fun y => ⟨fun _ => ⟨reach x y, reach y x⟩, fun _ => Set.mem_univ y⟩⟩,
    x, Set.mem_univ _, ?_⟩
  obtain ⟨n,hn,p⟩ := conn x x
  cases n with
  | zero => omega
  | succ k => exact ⟨k,p⟩

variable [DecidableEq V]
attribute [local instance] P2A.Walks.walkEnum

/-- Restrict first. Positive internal matrix entries witness walks using
only edges with both endpoints in the given component. -/
theorem induced_cyclic {D : Set V} [DecidablePred (· ∈ D)] (hc : G.cyclic D) :
    (G.induced D).cyclic Set.univ := by
  obtain ⟨ne,h⟩ := P2A.InternalWalks.cyclic_inputs G hc
  apply cyclic_of_positive _ ne
  intro x y
  obtain ⟨n,hn,hp⟩ := h x y
  exact ⟨n,hn,(P2A.InternalWalks.pow_pos_iff (G.induced D) x y n).mp hp⟩

variable (d : ℕ)

/-- Work backwards from a prescribed final window. Each edge of the incoming
walk creates one transition. The starting window agrees with the incoming
walk on their common prefix, and remembers its start even at width zero. -/
theorem slide_back {x y : V} {n : ℕ} (p : G.Walk x y n)
    (q : Path G d) (h : y = q.1) :
    ∃ r : Path G d, r.1 = x ∧
      (∀ (i : Fin d) (j : Fin n), i.val = j.val →
        word G id r i = P2A.LabelCounts.read G id p j) ∧
      Nonempty ((graph G d).Walk r q n) := by
  induction p with
  | nil => exact ⟨q,h.symm,fun _ j => Fin.elim0 j,⟨.nil q⟩⟩
  | @cons z m e t ih =>
    obtain ⟨r,hr,names,⟨walk⟩⟩ := ih h
    let a := prepend G e r hr.symm
    have head : first G a = e := first_prepend G e r hr.symm
    have tail : suffix G a = r := suffix_prepend G e r hr.symm
    refine ⟨initial G a, ?_, ?_, ?_⟩
    · rw [prefix_start, ← first_src G a, head]
    · intro i j eq
      rw [prefix_name]
      cases j using Fin.cases with
      | zero =>
        rw [show i.castSucc = (0 : Fin (d+1)) from Fin.ext eq]
        simpa only [P2A.LabelCounts.read, Fin.cons_zero] using head
      | succ j =>
        have lt : j.val < d := Nat.lt_trans (Nat.lt_succ_self j.val)
          (show j.succ.val < d from eq ▸ i.isLt)
        let k : Fin d := ⟨j.val,lt⟩
        rw [show i.castSucc = k.succ from Fin.ext eq, ← suffix_name, tail, names k j rfl]
        simp only [P2A.LabelCounts.read, Fin.cons_succ]
    · have step : (graph G d).Walk ((graph G d).dst a) q m := by
        change (graph G d).Walk (suffix G a) q m
        rw [tail]
        exact walk
      exact ⟨.cons a step⟩

/-- Feed the entire initial window, followed by any bridge to the terminal
window. The length is exact and the bridge may have length zero. -/
theorem join_windows (p q : Path G d) {n : ℕ} (b : G.Walk p.2.1 q.1 n) :
    Nonempty ((graph G d).Walk p q (d+n)) := by
  obtain ⟨r,hr,_,⟨t⟩⟩ := slide_back G d b q rfl
  obtain ⟨s,hs,names,⟨u⟩⟩ := slide_back G d p.2.2 r hr.symm
  have eq : s = p := path_ext G s p hs (fun i => names i i rfl)
  subst s
  exact ⟨P2A.PeriodSupport.append (graph G d) u t⟩

/-- Route through a positive loop. No assumption on the period is needed. -/
theorem positive_connection (hc : G.cyclic Set.univ) (p q : Path G d) :
    ∃ n : ℕ, 0 < n ∧ Nonempty ((graph G d).Walk p q n) := by
  obtain ⟨sc,c,hc',k,⟨loop⟩⟩ := hc
  obtain ⟨i,⟨u⟩⟩ := P2A.PeriodSupport.same_scc G sc (Set.mem_univ p.2.1) hc'
  obtain ⟨j,⟨v⟩⟩ := P2A.PeriodSupport.same_scc G sc hc' (Set.mem_univ q.1)
  exact ⟨d + (i + (k+1) + j), by omega,
    join_windows G d p q (P2A.PeriodSupport.append G
      (P2A.PeriodSupport.append G u loop) v)⟩

/-- A periodic base walk supplies a window at every width, even when
the width exceeds the length of the chosen loop. -/
theorem window_cyclic (hc : G.cyclic Set.univ) : (graph G d).cyclic Set.univ := by
  obtain ⟨x,_,n,⟨loop⟩⟩ := hc.2
  let p := P2A.TwoSidedLabels.periodic G loop (Nat.succ_pos n)
  exact cyclic_of_positive (graph G d) ⟨slice G p 0 d⟩ (positive_connection G d hc)

/-- Window graph on the internal edges of an actual cyclic component. -/
theorem component_windows {D : Set V} [DecidablePred (· ∈ D)] (hc : G.cyclic D) :
    (graph (G.induced D) d).cyclic Set.univ :=
  window_cyclic (G.induced D) d (induced_cyclic G hc)

end P2A.WindowCyclic
