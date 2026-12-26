import P2A.CriticalLift

/-! Critical classes over a selected family. The equivalence runs from
base classes to upper classes. It does not identify individual vertices. -/
namespace P2A.CriticalTypes

open P2A.Core P2A.CriticalLift
open scoped Classical Matrix.Norms.Operator

universe u v w z
variable {X : Type u} {E : Type v} {Y : Type w} {F : Type z}
  [Fintype X] [Fintype E] [Fintype Y] [Fintype F]
  [DecidableEq X] [DecidableEq Y]
  {G : Graph X E} {B : Graph Y F} (L : G.Lift B)

variable (U : Set (Set X)) (D : Set (Set Y))

/-- The fibre description quantifies over all upper sets, including
those not initially known to belong to the selected upper family. -/
theorem matching (pos : 0 < rho B)
    (base : ∀ d ∈ D, Critical B d)
    (closed : ∀ d ∈ D, ∀ c, CriticalOver L c d → c ∈ U)
    (size : Fintype.card D = Fintype.card U) :
    ∃ e : D ≃ U, ∀ d : D, L.vertex '' (e d).val = d.val ∧
      ∀ c : Set X, CriticalOver L c d.val ↔ c = (e d).val := by
  have supply := (critical_lift L pos).2.2.2.1
  have image (d : D) (c : Set X) (hc : CriticalOver L c d.val) :
      L.vertex '' c = d.val :=
    ((supply d.val (base _ d.property)).2.2.1 c hc).1
  have pick (d : D) : ∃ c : U, CriticalOver L c.val d.val := by
    obtain ⟨c, hc⟩ := (supply d.val (base _ d.property)).1
    exact ⟨⟨c, closed _ d.property c hc⟩, hc⟩
  choose f hf using pick
  have exactImage (d : D) := image d _ (hf d)
  have inj : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    rw [← exactImage a, ← exactImage b, eq]
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, size⟩
  refine ⟨Equiv.ofBijective f bij, fun d => ⟨exactImage d, ?_⟩⟩
  intro c
  change CriticalOver L c d.val ↔ c = (f d).val
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := bij.2 ⟨c, closed _ d.property c hc⟩
    have val : (f a).val = c := congrArg Subtype.val ha
    have ad : a = d := by
      apply Subtype.ext
      rw [← exactImage a, val, image d c hc]
    exact ad ▸ val.symm
  · rintro rfl
    exact hf d

variable {U : Set (Set X)} {D : Set (Set Y)}

/-- Both orientations of the graph of the equivalence. -/
theorem graph_iff (e : ↥D ≃ ↥U)
    (fib : ∀ d : D, ∀ c : Set X, CriticalOver L c d.val ↔ c = (e d).val)
    (c : U) (d : D) : CriticalOver L c.val d.val ↔ e.symm c = d := by
  rw [fib, ← Subtype.ext_iff]
  exact (e.symm_apply_eq).symm

theorem unique_lift (e : ↥D ≃ ↥U)
    (fib : ∀ d : D, ∀ c : Set X, CriticalOver L c d.val ↔ c = (e d).val)
    (d : D) : ∃! c, CriticalOver L c d.val :=
  ⟨(e d).val, (fib d _).mpr rfl, fun c hc => (fib d c).mp hc⟩

/-- Reach is preserved and reflected, in particular for distinct classes. -/
theorem reaches_iff (e : ↥D ≃ ↥U) (base : ∀ d ∈ D, Critical B d)
    (fib : ∀ d : D, ∀ c : Set X, CriticalOver L c d.val ↔ c = (e d).val)
    (a b : D) : B.reaches a.val b.val ↔ G.reaches (e a).val (e b).val := by
  rw [every_source L (base _ a.property) (base _ b.property)]
  constructor
  · intro p
    obtain ⟨c, hc, path⟩ := p _ ((fib a _).mpr rfl)
    rw [(fib b c).mp hc] at path
    exact path
  · intro path c hc
    rw [(fib a c).mp hc]
    exact ⟨_, (fib b _).mpr rfl, path⟩

end P2A.CriticalTypes
