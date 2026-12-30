import XSpin

/-! # Exact turning angles for a continuation through a vertex
At Q the real part of the relative tangent follows from the circle
equation and the common endpoint. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Klein.Column Real

theorem tangent_quarter (s : Wall) (y : ℝ) :
    unitDir s true y = Complex.I * unitDir s false y := by
  fin_cases s <;> simp [unitDir,Slice.mirror,Slice.straight,Slice.circular,Slice.line,Slice.arc,
    Slice.rotate,← mul_assoc]

theorem tangent_prod (s : Wall) (y : ℝ) :
    unitDir s false y * conj (unitDir s false y) = 1 := by
  have h : ‖unitDir s true y‖ = 1 := by
    change ‖dir s y‖ = 1
    have p := Radial.unit_normal s y
    unfold Radial.outward at p
    split at p <;> simpa using p
  rw [tangent_quarter,norm_mul,Complex.norm_I,one_mul] at h
  rw [Motion.mulbar,h]
  norm_num

private theorem rad : geoRad = 2 * ht * sin t₀ := by
  have h : ht^2*(1-4*sin t₀^2) = 1 := by
    have d : 0 < √(1-4*sin t₀^2) := by linarith only [heightD.1]
    have q : 0 < 1-4*sin t₀^2 := Real.sqrt_pos.mp d
    rw [ht,div_pow,Real.sq_sqrt q.le,one_pow,div_mul_cancel₀ _ q.ne']
  have r : geoRad^2 = ht^2-1 := Real.sq_sqrt (by nlinarith only [height.1])
  have e : geoRad^2 = (2*ht*sin t₀)^2 := by linear_combination r + h
  have a : 0 < 2 * ht * sin t₀ := mul_pos (by linarith only [height.1])
    (by linarith only [st.1])
  nlinarith only [a,e,geoRadius.1]

private theorem tilt (y : ℝ) : unitDir 0 false y = geoPhase t₀ := by
  change (1:ℂ) * geoPhase t₀ = _
  rw [one_mul]

private theorem base (y : ℝ) : unitDir 1 false y = 1 := by
  change (1:ℂ) * geoPhase 0 = _
  simp [geoPhase]

private theorem bend (y : ℝ) : unitDir 2 false y = Complex.I * Glass.phaseArc y := by
  change (1:ℂ) * Complex.I * Glass.phaseArc y = _
  rw [one_mul]

private theorem seventh : geoPhase t₀ ^ 7 = -1 := by
  rw [geoPhase,← Complex.exp_nat_mul]
  convert Complex.exp_pi_mul_I using 2
  unfold t₀
  push_cast
  ring

private theorem third : (unitDir 2 false 1 * conj (unitDir 0 false 1))^3 = -1 := by
  let z := unitDir 2 false 1 * conj (unitDir 0 false 1)
  have u : z * conj z = 1 := by
    simp only [z,map_mul,starRingEnd_self_apply]
    rw [mul_mul_mul_comm,tangent_prod,mul_comm _ (unitDir 0 false 1),tangent_prod,one_mul]
  have h : (ht:ℂ) - geoRad * Glass.phaseArc 1 = edgeQ * geoPhase t₀ :=
    wall_endpoint 2 true
  have eq : (geoRad:ℂ) * z =
      Complex.I * ((ht:ℂ) * conj (geoPhase t₀) - edgeQ) := by
    have p := tangent_prod 0 1
    rw [tilt] at p
    unfold z
    rw [bend,tilt]
    linear_combination -Complex.I * conj (geoPhase t₀) * h - Complex.I * (edgeQ:ℂ) * p
  have a : z.re = 1/2 := by
    have e := congrArg Complex.re eq
    simp [Complex.mul_im,Complex.mul_re,geoPhase,Complex.exp_ofReal_mul_I_im] at e
    apply mul_left_cancel₀ (show geoRad ≠ 0 by linarith only [geoRadius.1])
    linarith only [e,rad]
  have b : z + conj z = 1 := by
    apply Complex.ext <;> simp [a]
    norm_num
  change z ^ 3 = -1
  linear_combination (z+1)*z*b - (z+1)*u

def relativeTangent (s : Wall) (u : Bool) :=
  unitDir (incident s u) false (endY (incidentEnd s u)) * conj (unitDir s false (endY u))

theorem relative_power (s : Wall) (u : Bool) :
    relativeTangent s u ^ vertexOrder s u = -1 := by
  have r : unitDir 2 false (-1) = Complex.I := by
    rw [bend]
    simp [Glass.phaseArc,Slice.spiral,Slice.center]
  fin_cases s <;> cases u
  · change (unitDir 1 false (-1) * conj (unitDir 0 false (-1))) ^ 7 = -1
    rw [base,one_mul,tilt,← map_pow,seventh,map_neg,map_one]
  · exact third
  · change (unitDir 0 false (-1) * conj (unitDir 1 false (-1))) ^ 7 = -1
    rw [base,map_one,mul_one,tilt,seventh]
  · change (unitDir 2 false (-1) * conj (unitDir 1 false 1)) ^ 2 = -1
    rw [base,map_one,mul_one,r,pow_two,Complex.I_mul_I]
  · change (unitDir 1 false 1 * conj (unitDir 2 false (-1))) ^ 2 = -1
    rw [base,one_mul,r,Complex.conj_I,neg_sq,pow_two,Complex.I_mul_I]
  · change (unitDir 0 false 1 * conj (unitDir 2 false 1)) ^ 3 = -1
    have e := congrArg (starRingEnd ℂ) third
    rw [map_pow,map_mul,starRingEnd_self_apply,mul_comm,map_neg,map_one] at e
    exact e

#print axioms relative_power

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

