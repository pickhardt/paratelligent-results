import XRoute
import NTArclength

/-! # Endpoints of the mirror arcs

The endpoint of the circular wall has polar angle π/7. This identifies
the endpoint in the disk itself, so that the order labels used in the
finite computation match the coordinates of the analytic arcs. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Klein.Column Real

private theorem arc_sin : geoRad * sin Column.angle = edgeQ * sin t₀ := by
  have nz : geoRad ≠ 0 := by linarith only [geoRadius.1]
  rw [Column.angle,sin_arcsin (by linarith only [argRange.1]) argRange.2,Column.arg]
  field_simp

private theorem arc_cos : geoRad * cos Column.angle = ht - edgeQ * cos t₀ := by
  have q : 2*ht*cos t₀*edgeQ = 1 + edgeQ^2 := by
    have h := Real.sq_sqrt (show 0 ≤ (ht*cos t₀)^2 - 1 by nlinarith only [hcos.1])
    rw [edgeQ]
    linear_combination -h
  have u : geoRad^2 = ht^2 - 1 := Real.sq_sqrt (by nlinarith only [height.1])
  have p : 0 < geoRad * cos Column.angle :=
    mul_pos (by linarith only [geoRadius.1]) (by linarith only [cosU.1])
  have t : 0 < ht - edgeQ * cos t₀ := by
    linarith only [height.1,eqb.2,mul_le_mul_of_nonneg_left (cos_le_one t₀)
      (show 0 ≤ edgeQ by linarith only [eqb.1])]
  have a : (geoRad * cos Column.angle)^2 = (ht - edgeQ * cos t₀)^2 := by
    have r := congrArg (fun v : ℝ => v^2) arc_sin
    dsimp only at r
    linear_combination geoRad^2 * sin_sq_add_cos_sq Column.angle - r + u + q -
      edgeQ^2 * sin_sq_add_cos_sq t₀
  nlinarith only [p,t,a]

private theorem arc_end : pt 2 1 = (edgeQ:ℂ) * geoPhase t₀ := by
  change (ht:ℂ) - geoRad * Slice.spiral (-(Complex.I * Column.angle)) 1 = _
  have h : Slice.center 1 = 1 := by norm_num [Slice.center]
  rw [Slice.spiral,h,mul_one]
  apply Complex.ext <;>
    simp [geoPhase,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im] <;>
    linarith only [arc_sin,arc_cos]

def vertexPoint (m : ℕ) : ℂ :=
  if m = 2 then (edgeP:ℂ) else if m = 3 then (edgeQ:ℂ) * geoPhase t₀ else 0

def endY (upper : Bool) : ℝ := if upper then 1 else -1

theorem wall_endpoint (s : Wall) (u : Bool) :
    pt s (endY u) = vertexPoint (vertexOrder s u) := by
  have h : Slice.center 1 = 1 := by norm_num [Slice.center]
  have l : Slice.center (-1) = 0 := by simp [Slice.center]
  fin_cases s <;> cases u
  · change (edgeQ:ℂ)*geoPhase t₀*Slice.center ((-1:ℝ):ℂ) = 0
    rw [Complex.ofReal_neg,Complex.ofReal_one,l,mul_zero]
  · change (edgeQ:ℂ)*geoPhase t₀*Slice.center 1 = (edgeQ:ℂ)*geoPhase t₀
    rw [h,mul_one]
  · change (edgeP:ℂ)*geoPhase 0*Slice.center ((-1:ℝ):ℂ) = 0
    rw [Complex.ofReal_neg,Complex.ofReal_one,l,mul_zero]
  · change (edgeP:ℂ)*geoPhase 0*Slice.center 1 = (edgeP:ℂ)
    rw [h]; simp [geoPhase]
  · change (ht:ℂ) - geoRad * Slice.spiral (-(Complex.I * Column.angle)) ((-1:ℝ):ℂ) = (edgeP:ℂ)
    simp [Slice.spiral,l,edgeP]
  · exact arc_end

def incidentEnd (s : Wall) (u : Bool) : Bool :=
  if vertexOrder s u = 2 then !u else u

theorem incident_endpoint (s : Wall) (u : Bool) :
    pt (incident s u) (endY (incidentEnd s u)) = pt s (endY u) := by
  have e : vertexOrder (incident s u) (incidentEnd s u) = vertexOrder s u := by
    fin_cases s <;> cases u <;> decide +kernel
  rw [wall_endpoint,wall_endpoint,e]

theorem path_join (n : ℕ) (h : n < 18) :
    pt (pathWall n) (Glass.turn (backwards n)) =
    pt (pathWall (n+1)) (-Glass.turn (backwards (n+1))) := by
  have e (u : Bool) : Glass.turn u = endY (!u) := by cases u <;> rfl
  have f (u : Bool) : -Glass.turn u = endY u := by cases u <;> simp [Glass.turn,endY]
  rw [f,e,wall_endpoint,wall_endpoint,(path_step n h).2.1]
  rfl

#print axioms wall_endpoint
#print axioms incident_endpoint
#print axioms path_join


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

