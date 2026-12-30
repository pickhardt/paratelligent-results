import GeoHilbertSplit
import PeriodHodgeSurface

/-! Build the real-linear Hodge data in the measured cotangent frame.
Multiplication acts into the conjugate space. Its symmetry is the sole
compatibility of pointwise multiplication with the integral required here. -/
namespace Bolza.GeoHilbert.Data
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000
variable {H U W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W] (d : Data U W)
    (M : H →ₗ[ℝ] U →ₗ[ℝ] U) (commute : ∀ h x y, ⟪M h y,x⟫_ℂ = ⟪M h x,y⟫_ℂ)

def surface : PeriodHodge.Surface H U U W where
  M := M
  eta := d.eta
  del := d.del.toLinearMap.restrictScalars ℝ
  bar := (d.del.toLinearMap.restrictScalars ℝ).comp d.J.toLinearMap
  mirror := LinearIsometryEquiv.refl ℝ U
  conjugate := d.J
  involution := d.involution
  exchange w := (congrArg d.del (d.involution w)).symm
  cup := cup
  metric x := by
    change ⟪x,x⟫_ℂ = ((‖x‖^2 : ℝ) : ℂ)
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K x
  hermitian x y := (inner_conj_symm y x).symm
  embed := d.embed
  basis i := by
    change d.eta i = _
    rw [d.embed_single, map_one, one_smul]
  unitary := d.unitary
  dual := d.dual
  split := d.split
  closed := d.closed_embed
  stokes := d.stokes_all
  commute := commute

#print axioms surface
end
end Bolza.GeoHilbert.Data
