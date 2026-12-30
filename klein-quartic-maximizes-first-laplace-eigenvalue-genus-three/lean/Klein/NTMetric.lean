import NTCommon
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery

def gauge (b : ℕ) (y : ℝ) := factor (pt (wallAt b) y)
def jac (b : ℕ) (y : ℝ) := Tiles.Atlas.density (wallAt b) y

theorem speed (s : Wall) : (‖Slice.speed s‖ : ℂ) = Slice.speed s := by
  have p : 0 < edgeP := by linarith only [ep.1]
  have q : 0 < edgeQ := by linarith only [eqb.1]
  have r : 0 < geoRad := by linarith only [geoRadius.1]
  have a : 0 < Column.angle := by linarith only [edgeAngle.1]
  fin_cases s <;> simp [Slice.speed,norm_mul,Complex.norm_real,
    abs_of_pos p,abs_of_pos q,abs_of_pos r,abs_of_pos a]

theorem physical (b : ℕ) (hb : b ∈ range 36) (y : ℝ) (hy : |y| ≤ 1) :
    (jac b y : ℂ) * (gauge b y : ℂ)^2 = radialWeight (tile b).1 y / 2 := by
  have p : factor (pt (wallAt b) y) ≠ 0 := by linarith only [(conformal (wallAt b) y hy).1]
  have q : (factor (pt (wallAt b) y):ℂ) ≠ 0 := by exact_mod_cast p
  have e : radialWeight (tile b).1 y = Slice.speed (wallAt b) * (gauge b y : ℂ) := by
    rw [← (valid b hb).1,radialWeight,(slice (wallAt b) y false).1,
      (slice (wallAt b) y false).2.1,Complex.mul_conj,Complex.normSq_eq_norm_sq,gauge,factor]
    push_cast
    ring
  rw [e,jac,gauge,Tiles.Atlas.density,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_ofNat,speed]
  field_simp
  ring

theorem jac_cont (b : ℕ) : ContinuousOn (jac b) (Set.uIcc (-1:ℝ) 1) := by
  have h (s : Wall) : Continuous (pt s) := by
    unfold pt
    fin_cases s <;> simp [pt,Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  apply ContinuousOn.div continuousOn_const
  · have z := h (wallAt b)
    unfold factor
    fun_prop
  · intro y hy
    linarith only [(conformal (wallAt b) y (abs_le.mpr hy)).1]

#print axioms physical
end Glass
end
end Klein.Stability

