import MomentReference
import NineteenDeform

/-! # Companion fields as functions on the same measured surface

A gradient in a moving orthonormal frame is represented by a complex
number. The two weight triples transform by the inverse square of a
frame rotation. Only the real part of the scalar density is used. -/
namespace Bolza.Moment
open MeasureTheory First Deformation
noncomputable section
set_option maxHeartbeats 1900000
variable {X : Type} [MeasurableSpace X] (μ : Measure X)

abbrev Scalars := Fin 3 → Sample (Lp ℝ 2 μ) 1 allowance.f

structure Data where
  g : Fin 3 → Sample (Lp ℂ 2 μ) 2 allowance.f
  h : Fin 2 → Sample (Lp ℂ 2 μ) 3 allowance.e
  plus : Fin 3 → Sample (Lp ℂ ⊤ μ) 0.535 allowance.q
  minus : Fin 3 → Sample (Lp ℂ ⊤ μ) 0.535 allowance.q
  density : Sample (Lp ℂ ⊤ μ) 0.096 allowance.m

namespace Data
variable {μ} (d : Data μ)

/-- The scalar entries play no role in the compression of the corrected gradients. -/
def tensors (b : Bool) (x : X) : State where
  u := 0
  g i := (d.g i).val b x
  h i := (d.h i).val b x
  plus i := (d.plus i).val b x
  minus i := (d.minus i).val b x
  density := if b then 0 else ((d.density.poly) x).re

def raw (v : Scalars μ) (x : X) : State :=
  {d.tensors false x with u := fun i => (v i).poly x}

end Data
end
end Bolza.Moment
