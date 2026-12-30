import PContour
import RealPrimitivePull
import RealPrimitiveResidual

/-! # Smooth local primitives of the four modes in the unit frame

The analytic pullbacks of the two monic differentials extend in each
curve chart. Integrating their linear combinations and conjugating one
primitive produces the required smooth local primitive. -/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

private theorem unit_modes : RegularModes (fun _ => 1) := by
  intro g x
  obtain ⟨f,hf,ef⟩ := g.monic 0
  obtain ⟨h,hh,eh⟩ := g.monic 1
  refine ⟨fun s => x 0 * f s + x 1 * h s,
    (analyticAt_const.fun_mul hf).fun_add (analyticAt_const.fun_mul hh),?_⟩
  filter_upwards [ef,eh] with s e₁ e₂
  intro hp v
  rw [oneForm,rawOmega_regular _ _ _ hp,rawOmega_regular _ _ _ hp,e₁ hp,e₂ hp]
  simp only [Real.sqrt_one,Complex.ofReal_one,one_mul,div_one]
  ring

private theorem unit_zero : LocallyExact (fun _ => 1) 0 := by
  intro g
  refine ⟨fun _ => 0,contDiffAt_const,?_⟩
  exact Eventually.of_forall (by intro t _ v; simp)

theorem unit_harmonic (x y : Weights) :
    LocallyExact (fun _ => 1) (harmonicForm (fun _ => 1) x y) := by
  have e : (0 : TangentForm) - harmonicForm (fun _ => 1) (-x) (-y) =
      harmonicForm (fun _ => 1) x y := by
    funext p v
    simp [harmonicForm,oneForm]
    ring
  rw [← e]
  exact unit_zero.residual unit_modes localAntiderivative _ _

#print axioms unit_harmonic
end
end Bolza.Geo
