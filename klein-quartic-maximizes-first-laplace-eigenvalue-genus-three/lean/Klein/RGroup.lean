import RPrincipal
import RAttain

/-! Fix the principal congruence motions independently of any surface.
The squared half trace has a minimum on the nonidentity motions. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

namespace Hurwitz

theorem positive_root : ∃ e : ℝ, cubic e = 0 ∧ 1 < e := by
  obtain ⟨e,_,_,he,_,_,hp,_⟩ := cubic_roots
  exact ⟨e,he,hp⟩

def eta := positive_root.choose
theorem eta_spec : cubic eta = 0 ∧ 1 < eta := positive_root.choose_spec
def gamma := groupAt eta

theorem minimum :
    IsLeast {x : ℝ | ∃ f ∈ gamma, (f.origin ≠ 0 ∨ f.phase ≠ 1) ∧ x = f.halfTraceSq}
      ((2+3*eta+eta^2)^2/4) := by
  obtain ⟨he,hp⟩ := eta_spec
  obtain ⟨_,_,be,bu,bv,_⟩ := bounds he hp
  obtain ⟨f,hf,ne,m⟩ := attained he (places be bu bv).1 hp
  refine ⟨⟨f,hf,ne,m.symm⟩,?_⟩
  rintro _ ⟨g,hg,ng,rfl⟩
  exact lower he hp hg ng

#print axioms minimum
end Hurwitz

/-- Input to uniformization. The group is fixed before choosing the
immersion, the chamber coordinates or the lifted symmetries. -/
structure Uniformization where
  disk : Uniformizer
  lift : Symmetry.G → Motion
  fibers : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 →
    (SamePoint (disk.F x) (disk.F y) ↔ Related Hurwitz.gamma x y)
  normal : ∀ k x y, ‖x‖ < 1 → ‖y‖ < 1 → Related Hurwitz.gamma x y →
    Related Hurwitz.gamma (diskAct lift k x) (diskAct lift k y)
  product : ∀ i j k : Symmetry.G, (item i).times (item j) = item k → ∀ z, ‖z‖ < 1 →
    Related Hurwitz.gamma (diskAct lift k z) (diskAct lift i (diskAct lift j z))

def Uniformization.cover (u : Uniformization) : Covering :=
  ⟨u.disk,Hurwitz.gamma,u.lift,u.fibers,u.normal,u.product⟩

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

structure Chambers (a : Triangulation H μ ν g) where
  uniform : Uniformization
  base : S → Motion
  origin : Continuous (fun x => (base x).origin)
  phase : Continuous (fun x => (base x).phase)
  label : Continuous a.label
  motion : ∀ k, Continuous (a.move slides k)

namespace Chambers
variable (c : Chambers a)

def layout : Layout a :=
  ⟨c.uniform.cover,c.base,c.origin,c.phase,c.label,c.motion⟩

theorem arithmetic : c.layout.Arithmetic := by
  obtain ⟨u,v,b,p,q,h⟩ := Hurwitz.bounds Hurwitz.eta_spec.1 Hurwitz.eta_spec.2
  exact ⟨Hurwitz.eta,u,v,b,p,q,h⟩

theorem trace : c.layout.TraceBound := c.layout.trace_of_arithmetic c.arithmetic

#print axioms trace
end Chambers
end
end Klein.Stability.Tiles.Triangulation
