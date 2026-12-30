import UTriangle
import Geometry8

/-! The arithmetic triangle and the analytic triangle use different
vertices for the disk origin. Their angle and distance parameters agree
by the heptagon equation. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Real Column
open private Klein.Column.heptagon from Geometry8
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 29000

theorem t_angle : t eta = 2 * cos t₀ := by
  have f : t eta ^ 3 - t eta ^ 2 - 2 * t eta + 1 = 0 := by
    have e := eta_spec.1
    unfold t cubic at *
    linear_combination (eta^3+2*eta^2-eta-1) * e
  obtain ⟨l,k⟩ := Klein.Column.heptagon
  let x := t eta
  let y := 2*cos t₀
  have e : (x-y)*(x^2+x*y+y^2-x-y-2) = 0 := by
    unfold x y
    linear_combination f - k
  have u : 1.79 ≤ x := trace_limits.1
  have v : 1.5 ≤ y := by unfold y; linarith only [l]
  have p : 0 < x^2+x*y+y^2-x-y-2 := by
    nlinarith only [u,v,sq_nonneg (x-1.79),sq_nonneg (y-1.5),
      mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right p.ne')

theorem radial_sq : t eta ^ 2 - 3 = 1 - 4 * sin t₀ ^ 2 := by
  rw [t_angle]
  linear_combination 4 * sin_sq_add_cos_sq t₀

theorem radial_eq : √(t eta^2-3) = 1 / ht := by
  rw [radial_sq,ht,one_div,one_div,inv_inv]

theorem edge_range : 0 < edgeP ∧ edgeP < 1 := by
  constructor <;> linarith only [ep.1,ep.2]

theorem edge_identity : 2 * edgeP = √(t eta^2-3) * (1+edgeP^2) := by
  have hn : ht ≠ 0 := by linarith only [height.1]
  have l : 0 ≤ ht^2-1 := by nlinarith only [height.1]
  have e : geoRad^2 = ht^2-1 := Real.sq_sqrt l
  rw [radial_eq,div_mul_eq_mul_div,eq_div_iff hn,edgeP]
  linear_combination -e

theorem angle_identity : 1-edgeP^2 = 2*sin t₀ * (1+edgeP^2) := by
  have s : 0 < sin t₀ := by linarith only [st.1]
  have p : 0 < 1-edgeP^2 := by nlinarith only [edge_range.1,edge_range.2]
  have a := congrArg (fun x : ℝ => x^2) edge_identity
  dsimp only at a
  rw [mul_pow (√(t eta^2-3)),Real.sq_sqrt (sub_nonneg.mpr eta_split),radial_sq] at a
  have e : ((1-edgeP^2) - 2*sin t₀ * (1+edgeP^2)) *
      ((1-edgeP^2) + 2*sin t₀ * (1+edgeP^2)) = 0 := by
    linear_combination -a
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))

#print axioms t_angle
#print axioms radial_eq
#print axioms edge_identity
#print axioms angle_identity
#print axioms edge_range

end
end Klein.Stability.Tiles.Triangulation.Hurwitz
