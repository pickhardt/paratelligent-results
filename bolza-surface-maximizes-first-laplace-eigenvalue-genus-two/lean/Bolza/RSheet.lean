import RCuBase
import RealEnergy
import QMap

/-! # Wedge integrals on the two affine sheets -/
namespace Bolza.Geo.Pole
open PC PC.Bilinear PeriodHodge PeriodSym.Curve GeoProducts Quintic MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def integrand (i : Fin 2) (α : TangentForm) (x y : ℂ) :=
  (-2 * Complex.I) * monic i.val x y * anti α (basePoint (base.aff (x,y)))

def sheetInt (H : Diff) : Prop :=
  ∀ b : Bool, Integrable (fun x => H x (SheetArea.y b x))

def total (H : Diff) :=
  (∫ x : ℂ, H x (SheetArea.y true x)) + (∫ x : ℂ, H x (SheetArea.y false x))

end
end Bolza.Geo.Pole
