import MCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! # Spatial coordinates on the upper hyperboloid

The positive time coordinate is determined by the two spatial
coordinates. This gives the two connectedness properties needed
to lift continuous maps with the anchored plane as their domain. -/
namespace Klein.Pants.Weave.Paving.Joint
open Primitive Primitive.Lifted
noncomputable section
set_option Elab.async false

def onSky (v : ℝ × ℝ) : Sky :=
  ⟨(Real.sqrt (1 + v.1^2 + v.2^2),v),by
    constructor
    · change Real.sqrt (1 + v.1^2 + v.2^2) * Real.sqrt (1 + v.1^2 + v.2^2) -
        (v.1*v.1 + v.2*v.2) = 1
      rw [← sq,Real.sq_sqrt (by positivity)]
      ring
    · exact Real.sqrt_pos.mpr (by positivity : 0 < 1 + v.1^2 + v.2^2)⟩

def skyChart : Sky ≃ₜ ℝ × ℝ where
  toFun p := p.val.2
  invFun := onSky
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change Real.sqrt (1 + p.val.2.1^2 + p.val.2.2^2) = p.val.1
    have e := p.property.1
    unfold lor Lifted.dot at e
    rw [show 1 + p.val.2.1^2 + p.val.2.2^2 = p.val.1^2 by linarith only [e]]
    exact Real.sqrt_sq p.property.2.le
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := by
    unfold onSky
    fun_prop

theorem sky_simple : SimplyConnectedSpace Sky := by
  letI : ContractibleSpace Sky := skyChart.contractibleSpace
  infer_instance

theorem sky_local : LocPathConnectedSpace Sky :=
  skyChart.symm.isQuotientMap.locPathConnectedSpace

#print axioms sky_simple
#print axioms sky_local
end
end Klein.Pants.Weave.Paving.Joint
