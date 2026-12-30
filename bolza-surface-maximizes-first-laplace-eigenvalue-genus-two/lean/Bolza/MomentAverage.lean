import MomentParityBase
import NineteenActionLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Reflection covariance of the integrated compression

Use the same measurable symmetries as in the scalar action. The second
reflection is the composition of the clockwise turn with reflection in
the real axis. Each is an area-preserving measurable equivalence, so the
change of variables is valid for all real representatives. -/
namespace Bolza.Moment
open Quasi.Mirrors MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def reflection (a : Frame μ) (i : Fin 3) (x : X) :=
  if i = 1 then a.g 0 (a.g 1 x) else a.g i x

theorem reflection_integral (a : Frame μ) (i : Fin 3) (g : X → ℝ) :
    (∫ x, g (reflection a i x) ∂μ) = ∫ x, g x ∂μ := by
  by_cases h : i = 1
  · simp only [reflection,h,if_true]
    exact ((a.mp 1).integral_comp' (fun x => g (a.g 0 x))).trans ((a.mp 0).integral_comp' g)
  · simp only [reflection,h,if_false]
    exact (a.mp i).integral_comp' g

theorem integral_axes (a : Frame μ) (f : X → State) (i : Fin 3) (b : Bool)
    (h : ∀ᵐ x ∂μ, (State.mirror i (f x)).axes b = (f (reflection a i x)).axes b) :
    State.integralAxes (fun g => ∫ x, g x ∂μ) (fun x => State.mirror i (f x)) b =
      State.integralAxes (fun g => ∫ x, g x ∂μ) f b := by
  have entry (d : First.Triple → ℝ) :
      (∫ x, d ((State.mirror i (f x)).axes b) ∂μ) = ∫ x, d ((f x).axes b) ∂μ := by
    refine Eq.trans ?_ (reflection_integral a i (fun x => d ((f x).axes b)))
    exact integral_congr_ae (h.mono (fun _ e => congrArg d e))
  have quad (q : First.Triple → First.Quad) :
      State.integralQuad (fun g => ∫ x, g x ∂μ) (fun x => q ((State.mirror i (f x)).axes b)) =
      State.integralQuad (fun g => ∫ x, g x ∂μ) (fun x => q ((f x).axes b)) := by
    rw [State.integralQuad,State.integralQuad,First.Quad.mk.injEq]
    exact ⟨entry (fun v => (q v).xx),entry (fun v => (q v).yy),entry (fun v => (q v).zz),
      entry (fun v => (q v).yz),entry (fun v => (q v).zx),entry (fun v => (q v).xy)⟩
  rw [State.integralAxes,State.integralAxes,First.Triple.mk.injEq]
  exact ⟨quad First.Triple.X,quad First.Triple.Y,quad First.Triple.Z⟩

#print axioms reflection_integral
#print axioms integral_axes
end
end Bolza.Moment
