import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Connected.PathConnected

/-! Marked cycles in a locally trivial family.

A chart needs only the forward map into the model fiber, on the locus
where the loops live. Thus it may be the restriction of a trivialization
of a compact family to an affine open set. The free homotopy law is used
on a *single* fiber. No homotopy fixing a basepoint is needed. -/
namespace Bolza.PC.MarkedCycles
open Set
noncomputable section

variable {B E D : Type} [TopologicalSpace B] [TopologicalSpace E]

/-- The family is cut out by a predicate on the ambient product.
The values of the marking on maps which are not loops are immaterial. -/
structure Chart (P : B → E → Prop) (mark : B → (unitInterval → E) → D) (b : B) where
  U : Set B
  around : b ∈ U
  isOpen : IsOpen U
  connected : IsPathConnected U
  F : Type
  [topology : TopologicalSpace F]
  project : B × E → F
  cont : ContinuousOn project {p | p.1 ∈ U ∧ P p.1 p.2}
  read : (unitInterval → F) → D
  free : ∀ H : unitInterval → unitInterval → F, Continuous (Function.uncurry H) →
    (∀ s, H s 1 = H s 0) → read (H 0) = read (H 1)
  marked : ∀ u ∈ U, ∀ c : unitInterval → E, Continuous c → c 1 = c 0 →
    (∀ r, P u (c r)) → mark u c = read (fun r => project (u,c r))

variable {P : B → E → Prop} {mark : B → (unitInterval → E) → D}
    (charts : ∀ b, Nonempty (Chart P mark b))
    (loop : B → unitInterval → E) (joint : Continuous (Function.uncurry loop))
    (closed : ∀ b, loop b 1 = loop b 0) (fiber : ∀ b r, P b (loop b r))

include charts joint closed fiber

theorem locally_constant : IsLocallyConstant (fun b => mark b (loop b)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro b
  obtain ⟨c⟩ := charts b
  letI := c.topology
  refine ⟨c.U,c.isOpen,c.around,?_⟩
  intro u hu
  obtain ⟨p,hp⟩ := c.connected.joinedIn u hu b c.around
  let H (s r : unitInterval) := c.project (p s,loop (p s) r)
  have hH : Continuous (Function.uncurry H) := by
    have h₁ : Continuous (fun z : unitInterval × unitInterval => p z.1) :=
      p.continuous.comp continuous_fst
    have h₂ : Continuous (fun z : unitInterval × unitInterval => loop (p z.1) z.2) :=
      joint.comp (h₁.prodMk continuous_snd)
    exact c.cont.comp_continuous (h₁.prodMk h₂) (fun z => ⟨hp z.1,fiber _ _⟩)
  have heq := c.free H hH (fun s => by simp only [H,closed])
  have hloop (w : B) : Continuous (loop w) :=
    joint.comp (show Continuous (fun t : unitInterval => (w,t)) from
      continuous_const.prodMk continuous_id)
  rw [c.marked u hu _ (hloop u) (closed u) (fiber u),
    c.marked b c.around _ (hloop b) (closed b) (fiber b)]
  simpa only [H,Path.source,Path.target] using heq

/-- A continuously varying family of loops gives one marked class
on a connected base. This applies to any discrete invariant of free
homotopy with a compatible system of local charts. -/
theorem constant [PreconnectedSpace B] (b u : B) : mark b (loop b) = mark u (loop u) :=
  (locally_constant charts loop joint closed fiber).apply_eq_of_preconnectedSpace b u

#print axioms constant
end
end Bolza.PC.MarkedCycles
