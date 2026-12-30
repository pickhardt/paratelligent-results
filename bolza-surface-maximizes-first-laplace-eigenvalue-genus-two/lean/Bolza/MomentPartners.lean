import MomentPair
import MomentData

/-! # The functional model of the deformation coefficients -/
namespace Bolza.Moment.Data
open MeasureTheory First Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (d : Data μ)

def Orth : Prop := ∀ (b : Bool) (x y : ℝ),
  ‖x • (d.h 0).val b + y • (d.h 1).val b‖^2 =
    x^2 * ‖(d.h 0).val b‖^2 + y^2 * ‖(d.h 1).val b‖^2

def partners (o : d.Orth) : Partners (Lp ℝ 2 μ) where
  A := Lp ℂ ⊤ μ
  G := Lp ℂ 2 μ
  V := varPair μ
  weighted := wPair μ
  mass := mPair μ
  g := d.g
  h := d.h
  orthogonal := o
  plus := d.plus
  minus := d.minus
  density := d.density

def fields (o : d.Orth) (v : Scalars μ) :
    Fields (Lp ℂ ⊤ μ) (Lp ℝ 2 μ) (Lp ℂ 2 μ) Cub.actual allowance :=
  (d.partners o).fields v

#print axioms partners
#print axioms fields
end
end Bolza.Moment.Data
