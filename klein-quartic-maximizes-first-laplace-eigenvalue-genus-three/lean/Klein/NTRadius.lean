import NTMetric
/-! Every point on the bent edge stays inside the certified disk. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery

theorem arcRadius (y : ℝ) (hy : |y| ≤ 1) :
    ‖(ht:ℂ) - geoRad * phaseArc y‖ ≤ 0.301 := by
  let t := Column.angle * ((1+y)/2)
  have h : 0 ≤ t := mul_nonneg angleRange.1 (by linarith only [(abs_le.mp hy).1])
  have k : t ≤ Column.angle :=
    mul_le_of_le_one_right angleRange.1 (by linarith only [(abs_le.mp hy).2])
  have ct : 0.9972 ≤ cos t :=
    le_trans (by linarith only [cosU.1] : 0.9972 ≤ cos Column.angle)
      (Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith only [angleRange.2,pi_pos]) k)
  have rep : phaseArc y = Complex.exp ((-t:ℝ) * Complex.I) := by
    rw [phaseArc,Slice.spiral,Slice.center]
    congr 1
    dsimp only [t]
    push_cast
    ring
  have p : ‖(ht:ℂ) - geoRad * phaseArc y‖^2 =
      edgeP^2 + 2*ht*geoRad*(1-cos t) := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_mul,
      Complex.normSq_ofReal,Complex.normSq_ofReal,rep,Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp [Complex.mul_re,Complex.exp_re,edgeP]
    ring
  have hp : 0 < edgeP := by linarith only [ep.1]
  have h1 : 0 < ht := by linarith only [height.1]
  have h2 : 0 < geoRad := by linarith only [geoRadius.1]
  have a := pow_le_pow_left₀ hp.le (show edgeP ≤ 0.2661 by linarith only [ep.2]) 2
  have b := mul_le_mul (show 2*ht ≤ 2*2.013 by linarith only [height.2])
    (show geoRad ≤ 1.747 by linarith only [geoRadius.2]) h2.le (by norm_num)
  have v := mul_le_mul b (show 1-cos t ≤ 0.0028 by linarith only [ct])
    (sub_nonneg.mpr (cos_le_one t)) (by norm_num)
  exact le_of_sq_le_sq (by rw [p];linarith only [a,v]) (by norm_num)

theorem pointRadius (s : Wall) (y : ℝ) (h : |y| ≤ 1) : ‖pt s y‖ ≤ 0.301 := by
  fin_cases s
  · change ‖((edgeQ:ℂ)*geoPhase t₀) * Slice.center y‖ ≤ _
    rw [norm_mul,norm_mul,norm_geoPhase,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (center_small h)).trans Slice.boundQ
  · change ‖((edgeP:ℂ)*geoPhase 0) * Slice.center y‖ ≤ _
    rw [norm_mul,norm_mul,norm_geoPhase,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (center_small h)).trans
      (Slice.boundP.trans (by norm_num))
  · exact arcRadius _ h

#print axioms pointRadius
end Glass
end
end Klein.Stability

