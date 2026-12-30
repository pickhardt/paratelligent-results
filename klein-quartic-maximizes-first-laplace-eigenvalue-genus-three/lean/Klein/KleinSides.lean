import XReturn
import VIdentify

/-! # The three open sides of the standard sector

The radial segments lie strictly inside the circular inequality.
On the circular wall the polar angle is strictly between the two rays. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz DeckFrame Klein.Column Real
open private circle_eq from XFlatten
open private arc_sin arc_cos from XVertex

private theorem circle_wall (y : ℝ) :
    2*(pt 2 y).re = √(t eta^2-3)*(1+‖pt 2 y‖^2) := by
  rw [Hurwitz.radial_eq,one_div,← div_eq_inv_mul,eq_div_iff (show ht ≠ 0 by linarith only [height.1]),
    Radial.norm_identity]
  linear_combination -circle_eq y

private theorem scaled_ray {z : ℂ} (hz : ‖z‖ < 1)
    (e : 2*z.re = √(t eta^2-3)*(1+‖z‖^2)) (r : ℝ) (a : 0 < r) (b : r < 1) :
    2*(r*z).re < √(t eta^2-3)*(1+‖(r:ℂ)*z‖^2) := by
  have k : 0 < √(t eta^2-3) := by
    rw [Hurwitz.radial_eq]
    exact one_div_pos.mpr (by linarith only [height.1])
  have v : 0 < 1 - r * ‖z‖^2 := by
    have c : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
    exact sub_pos.mpr ((mul_lt_mul_of_pos_left c a).trans (by simpa))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  linear_combination r * e + mul_pos k (mul_pos (sub_pos.mpr b) v)

private theorem p_endpoint :
    2*((edgeP:ℂ)).re = √(t eta^2-3)*(1+‖(edgeP:ℂ)‖^2) := by
  rw [Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact edge_identity

private theorem q_endpoint :
    2*((edgeQ:ℂ)*geoPhase t₀).re = √(t eta^2-3)*(1+‖(edgeQ:ℂ)*geoPhase t₀‖^2) := by
  have a : pt 2 1 = edgeQ * geoPhase t₀ := wall_endpoint 2 true
  rw [← a]
  exact circle_wall _

private theorem center_real (y : ℝ) : Slice.center y = (((1+y)/2:ℝ):ℂ) := by
  unfold Slice.center
  push_cast
  rfl

private theorem bend_coords (y : ℝ) :
    (pt 2 y).re = ht - geoRad*cos (Column.angle * ((1+y)/2)) ∧
    (pt 2 y).im = geoRad*sin (Column.angle * ((1+y)/2)) := by
  have e : pt 2 y = (ht:ℂ) - geoRad * Glass.phaseArc y := rfl
  rw [e,Glass.phaseArc,Slice.spiral,center_real]
  simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,mul_comm]

private theorem bend_inside (y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) :
    0 < (pt 2 y).im ∧ cos t₀*(pt 2 y).im < sin t₀*(pt 2 y).re := by
  let a := Column.angle * ((1+y)/2)
  have p : 0 < Column.angle := by linarith only [edgeAngle.1]
  have l : 0 < a := mul_pos p (by linarith only [hy.1])
  have u : a < Column.angle := by
    apply mul_lt_of_lt_one_right p
    linarith only [hy.2]
  have b : t₀ + Column.angle ≤ π / 2 := by
    rw [t₀]
    linarith only [edgeAngle.2,Real.pi_gt_three]
  have k : 0 < geoRad := by linarith only [geoRadius.1]
  rw [(bend_coords y).1,(bend_coords y).2]
  refine ⟨mul_pos k (sin_pos_of_pos_of_lt_pi l (u.trans (by linarith only [angleRange.2,pi_pos]))),?_⟩
  have m : sin (t₀+a) < sin (t₀+Column.angle) :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by unfold t₀; linarith only [l,pi_pos]) b
      (add_lt_add_left u _)
  rw [sin_add,sin_add] at m
  unfold a at m
  linear_combination geoRad * m + sin t₀ * arc_cos + cos t₀ * arc_sin


theorem open_side (s : Wall) (y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) :
    pt s y ∈ sector ∧ onEdge s (pt s y) ∧ ∀ j, onEdge j (pt s y) → j = s := by
  have w : ‖pt s y‖ < 1 :=
    (Atlas.radius _ _ (abs_le.mpr (Set.Ioo_subset_Icc_self hy))).trans_lt (by norm_num)
  let r := (1+y)/2
  have a : 0 < r := by unfold r; linarith only [hy.1]
  have b : r < 1 := by unfold r; linarith only [hy.2]
  have k : 0 < sin t₀ := by linarith only [st.1]
  have p := Hurwitz.edge_range
  have q : 0 < edgeQ ∧ edgeQ < 1 := by constructor <;> linarith only [eqb.1,eqb.2]
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by fin_cases s <;> decide) with rfl | rfl | rfl
  · have e : pt 0 y = r * ((edgeQ:ℂ)*geoPhase t₀) := by
      change (edgeQ:ℂ)*geoPhase t₀*Slice.center y = _
      rw [center_real,mul_comm]
    have c : 2*(pt 0 y).re < √(t eta^2-3)*(1+‖pt 0 y‖^2) := by
      rw [e]
      exact scaled_ray (by rw [norm_mul,norm_geoPhase,mul_one,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos q.1]; exact q.2) q_endpoint _ a b
    have m : 0 < (pt 0 y).im := by
      rw [e]
      simp [Complex.mul_im,geoPhase,Complex.exp_ofReal_mul_I_im]
      exact mul_pos a (mul_pos q.1 k)
    have d : cos t₀*(pt 0 y).im = sin t₀*(pt 0 y).re := by
      rw [e]
      simp [Complex.mul_im,Complex.mul_re,geoPhase,Complex.exp_ofReal_mul_I_im,
        Complex.exp_ofReal_mul_I_re]
      ring
    refine ⟨⟨w,m.le,d.le,c.le⟩,d,?_⟩
    intro j h
    fin_cases j
    · rfl
    · exact False.elim (m.ne' h)
    · exact False.elim (c.ne h)
  · have e : pt 1 y = r * (edgeP:ℂ) := by
      change (edgeP:ℂ)*geoPhase 0*Slice.center y = _
      rw [center_real]
      simp [geoPhase,r,mul_comm]
    have c : 2*(pt 1 y).re < √(t eta^2-3)*(1+‖pt 1 y‖^2) := by
      rw [e]
      exact scaled_ray (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.1]; exact p.2)
        p_endpoint _ a b
    have m : (pt 1 y).im = 0 := by simp [e]
    have d : cos t₀*(pt 1 y).im < sin t₀*(pt 1 y).re := by
      rw [m,mul_zero,e]
      simp [Complex.mul_re]
      exact mul_pos k (mul_pos a p.1)
    refine ⟨⟨w,m.ge,d.le,c.le⟩,m,?_⟩
    intro j h
    fin_cases j
    · exact False.elim (d.ne h)
    · rfl
    · exact False.elim (c.ne h)
  · obtain ⟨m,d⟩ := bend_inside y hy
    refine ⟨⟨w,m.le,d.le,(circle_wall y).le⟩,circle_wall y,?_⟩
    intro j h
    fin_cases j
    · exact False.elim (d.ne h)
    · exact False.elim (m.ne' h)
    · rfl

#print axioms open_side


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

