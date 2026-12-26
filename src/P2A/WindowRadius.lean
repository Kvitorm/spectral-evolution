import P2A.WindowGraph
import P2A.CriticalLift

/-!
Spectral radius of a named higher-block presentation.
A window remembers a path, including the vertex of a path of length zero.
The outgoing lift reads the final edge, with its name and multiplicity intact.
-/
namespace P2A.WindowRadius
open P2A.Core P2A.LabelCounts P2A.WindowGraph P2A.TwoSidedLabels
open scoped Classical

noncomputable section
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E)

/-- Each outgoing name extends a fixed prefix in exactly one way. -/
theorem extend_last {d : ℕ} (p : Path G d) (e : E) (h : G.src e = p.2.1) :
    ∃! q : Path G (d+1), initial G q = p ∧ word G id q (Fin.last d) = e := by
  have build : ∀ (n : ℕ) (x : Path G n), G.src e = x.2.1 →
      ∃ q : Path G (n+1), q.1 = x.1 ∧
        (∀ i : Fin n, word G id q i.castSucc = word G id x i) ∧
        word G id q (Fin.last n) = e := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hxy := (Walks.zeroEquiv G x.1 x.2.1 x.2.2).property
      exact ⟨⟨G.src e, G.dst e, .cons e (.nil _)⟩, hx.trans hxy.symm,
        fun i => Fin.elim0 i, rfl⟩
    | succ n ih =>
      intro x hx
      obtain ⟨q, hs, hp, he⟩ := ih (suffix G x) (hx.trans (suffix_end G x).symm)
      have hj := (hs.trans (suffix_start G x)).symm
      refine ⟨prepend G (first G x) q hj, ?_, ?_, ?_⟩
      · rw [← first_src G (prepend G _ _ _), first_prepend, first_src]
      · intro i
        cases i using Fin.cases with
        | zero => exact first_prepend G (first G x) q hj
        | succ j =>
          change word G id (prepend G (first G x) q hj) j.castSucc.succ = _
          rw [← suffix_name, suffix_prepend, hp, suffix_name]
      · change word G id (prepend G (first G x) q hj) (Fin.last n).succ = _
        rw [← suffix_name, suffix_prepend, he]
  obtain ⟨q, hs, hp, he⟩ := build d p h
  refine ⟨q, ⟨path_ext G _ _ ((prefix_start G q).trans hs) (fun i =>
    (prefix_name G q i).trans (hp i)), he⟩, ?_⟩
  rintro r ⟨hr, hl⟩
  apply path_ext G r q
  · rw [← prefix_start G r, hr, hs]
  intro i
  cases i using Fin.lastCases with
  | last => exact hl.trans he.symm
  | cast j => rw [← prefix_name, hr, hp]

variable [DecidableEq V] (d : ℕ)
attribute [local instance] Walks.walkEnum

/-- A positive return at each vertex suffices. No common period is required. -/
def terminalLift (ret : ∀ x, ∃ k : ℕ, 0 < k ∧ 0 < (G.adj ^ k) x x) :
    (graph G d).Lift G where
  vertex p := p.2.1
  edge q := word G id q (Fin.last d)
  source q := by
    change (initial G q).2.1 = G.src (word G id q (Fin.last d))
    cases d with
    | zero =>
      have h := (Walks.zeroEquiv G _ _ (initial G q).2.2).property
      exact h.symm.trans ((prefix_start G q).trans (first_src G q).symm)
    | succ n =>
      have h := (chain G (initial G q).2.2).2.1 (Fin.last n) rfl
      change G.dst (word G id (initial G q) (Fin.last n)) = _ at h
      rw [prefix_name] at h
      exact h.symm.trans ((chain G q.2.2).2.2 (Fin.last n).castSucc (Fin.last (n+1)) rfl)
  target q := (suffix_end G q).trans ((chain G q.2.2).2.1 (Fin.last d) rfl).symm
  onto := by
    intro x
    obtain ⟨k, hk, hx⟩ := ret x
    obtain ⟨q⟩ := (InternalWalks.pow_pos_iff G x x k).mp hx
    refine ⟨slice G (periodic G q hk) (-(d : ℤ)) d, ?_⟩
    change G.src ((periodic G q hk).val (-(d : ℤ) + d)) = x
    rw [neg_add_cancel]
    exact (chain G q).1 (phase hk 0) (by simp [phase])
  outgoing := fun x e h => extend_last G x e h

/-- The radius of the complex adjacency, in the project's real convention. -/
theorem radius (h : G.cyclic Set.univ) :
    CriticalLift.rho (graph G d) = CriticalLift.rho G := by
  refine CriticalLift.ambient (terminalLift G d ?_)
  intro x
  let y : (Set.univ : Set V) := ⟨x, Set.mem_univ _⟩
  obtain ⟨k, hk, hp⟩ := InternalWalks.cyclic_positive G h y y
  rw [InternalWalks.scc_pow G h.1] at hp
  exact ⟨k, hk, hp⟩

/-- Work entirely inside the cyclic class, keeping all internal names. -/
theorem component_radius (D : Set V) [DecidablePred (· ∈ D)] (h : G.cyclic D)
    (j w : ℕ) :
    CriticalLift.rho (graph (G.induced D) (j*w)) = CriticalLift.rho (G.induced D) := by
  refine CriticalLift.ambient (terminalLift (G.induced D) (j*w) ?_)
  exact fun x => InternalWalks.cyclic_positive G h x x

/-- The width of the recoding window uses the full declared span. -/
theorem one_step_radius {A : Type u} [Fintype A] (f : Rule A)
    [DecidableEq (f.Boundary ⟨1⟩)] (D : Set (Pair (f.Boundary ⟨1⟩)))
    [DecidablePred (· ∈ D)] (h : (Iterate.Q f ⟨1⟩ one_pos).cyclic D) (j : ℕ) :
    CriticalLift.rho (graph ((Iterate.Q f ⟨1⟩ one_pos).induced D) (j*f.span)) =
      CriticalLift.rho ((Iterate.Q f ⟨1⟩ one_pos).induced D) :=
  component_radius _ D h j f.span

end
end P2A.WindowRadius
