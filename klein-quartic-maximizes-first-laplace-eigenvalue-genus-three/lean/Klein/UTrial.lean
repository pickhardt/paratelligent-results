import UTrialBase

/-! The involution exchanges the two circular-edge conditions with
linear inequalities for the rays, and preserves the upper half-disk. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Column (edgeP t₀)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

def sector : Set ℂ := {z | ‖z‖ < 1 ∧ 0 ≤ z.im ∧
    Real.cos t₀*z.im ≤ Real.sin t₀*z.re ∧
    2*z.re ≤ Real.sqrt (t eta^2-3)*(1+‖z‖^2)}

theorem swap_circle {z : ℂ} (hz : ‖z‖ < 1) :
    (swap z).re*‖swapDen z‖^2 =
      ((1+edgeP^2)/2)*(Real.sqrt (t eta^2-3)*(1+‖z‖^2)-2*z.re) := by
  rw [(swap_coord hz).1]
  linear_combination (1+‖z‖^2)/2 * edge_identity

private theorem radial_coeff :
    2*(1+edgeP^2) - 4*edgeP*Real.sqrt (t eta^2-3) =
      4*(1-edgeP^2)*Real.sin t₀ := by
  apply mul_left_cancel₀ (show (1+edgeP^2) ≠ 0 by positivity)
  linear_combination 2 * (1-edgeP^2) * angle_identity + 4 * edgeP * edge_identity

theorem swap_angle {z : ℂ} (hz : ‖z‖ < 1) :
    (Real.sqrt (t eta^2-3)*(1+‖swap z‖^2)-2*((swap z).re+t eta*(swap z).im))*‖swapDen z‖^2 =
      4*(1-edgeP^2)*(Real.sin t₀*z.re-Real.cos t₀*z.im) := by
  obtain ⟨e,f⟩ := swap_coord hz
  rw [sub_mul,mul_assoc,swap_radial hz,mul_assoc 2,add_mul (swap z).re,e,mul_assoc (t eta),f]
  linear_combination -(1+‖z‖^2) * edge_identity +
    z.re * radial_coeff - 2 * (1-edgeP^2) * z.im * t_angle

private theorem nonneg_transfer {u v a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : u*a = b*v) : 0 ≤ u ↔ 0 ≤ v := by
  constructor
  · intro hu
    exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg hu ha.le : 0 ≤ b*v) hb
  · intro hv
    exact nonneg_of_mul_nonneg_left (h.symm ▸ mul_nonneg hb.le hv : 0 ≤ u*a) ha

theorem sector_iff {z : ℂ} (hz : ‖z‖ < 1) :
    z ∈ sector ↔ swap z ∈ region := by
  have p : 0 < 1-edgeP^2 := by nlinarith only [edge_range.1,edge_range.2]
  have a := nonneg_transfer (swap_pos hz) (by positivity) (swap_circle hz)
  have b := nonneg_transfer (swap_pos hz) p (swap_coord hz).2
  have c := nonneg_transfer (swap_pos hz) (by positivity) (swap_angle hz)
  rw [sub_nonneg] at a
  rw [sub_nonneg,sub_nonneg] at c
  exact ⟨fun h => ⟨swap_maps hz,a.mpr h.2.2.2,b.mpr h.2.1,c.mpr h.2.2.1⟩,
    fun h => ⟨hz,b.mp h.2.2.1,c.mp h.2.2.2,a.mp h.2.1⟩⟩

#print axioms swap_angle
#print axioms sector_iff
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

