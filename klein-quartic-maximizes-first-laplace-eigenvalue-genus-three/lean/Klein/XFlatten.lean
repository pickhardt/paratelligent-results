import XVertex
import RMobDisk
import WNormal
import UAngle

/-! # Oriented straightening of each side
Rotate the two rays to the real diameter. For the circular wall,
move P to the origin and turn its upward tangent to the right.
The circle equation makes the imaginary part vanish identically. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Klein.Column

private def rayMotion (θ : ℝ) : Motion :=
  ⟨0,conj (geoPhase θ),by simp,by rw [Complex.norm_conj,norm_geoPhase]⟩

private theorem ray_at (θ r y : ℝ) :
    (rayMotion θ).atZ (r * geoPhase θ * Slice.center y) = r * Slice.center y := by
  have h : geoPhase θ * conj (geoPhase θ) = 1 := by
    rw [Motion.mulbar,norm_geoPhase]
    norm_num
  simp [Motion.atZ,rayMotion]
  linear_combination (r:ℂ) * Slice.center y * h

private theorem ray_flat (θ r : ℝ) (hr : 0 < r) :
    let f := fun y : ℝ => (rayMotion θ).atZ (r * geoPhase θ * Slice.center y)
    f (-1) = 0 ∧ (∀ y ∈ Atlas.interval, (f y).im = 0) ∧ 0 < (f 1).re := by
  dsimp only
  simp_rw [ray_at]
  refine ⟨by simp [Slice.center],fun y _ => ?_,?_⟩
  · simp [Complex.mul_im,Slice.center,Complex.div_im]
  · have h : Slice.center 1 = 1 := by norm_num [Slice.center]
    simpa [h] using hr

private def bend : Motion :=
  ⟨Complex.I * edgeP,-Complex.I,by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Hurwitz.edge_range.1]
    exact Hurwitz.edge_range.2,by simp⟩

private theorem bend_den (z : ℂ) : bend.den z = 1 - edgeP * z := by
  simp only [Motion.den,bend,map_mul,Complex.conj_I,Complex.conj_ofReal]
  linear_combination (edgeP:ℂ) * z * Complex.I_mul_I

private theorem bend_at (z : ℂ) :
    bend.atZ z = (Complex.I * edgeP - Complex.I * z) / (1 - edgeP * z) := by
  rw [← bend_den]
  change (Complex.I * edgeP + -Complex.I * z) / bend.den z = _
  rw [neg_mul,sub_eq_add_neg]

private theorem circle_eq (y : ℝ) :
    1 + (pt 2 y).re^2 + (pt 2 y).im^2 = 2 * ht * (pt 2 y).re := by
  have c : ‖pt 2 y - ht‖^2 = geoRad^2 := by
    change ‖((ht:ℂ) - geoRad * Glass.phaseArc y) - ht‖^2 = _
    have a : ‖Glass.phaseArc y‖^2 = 1 := by
      have t := Glass.arc_unit y
      rw [Motion.mulbar] at t
      exact_mod_cast t
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,mul_pow,a,mul_one,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [Radial.norm_identity,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,sub_zero] at c
  have k : geoRad^2 = ht^2 - 1 := Real.sq_sqrt (by nlinarith only [height.1])
  linear_combination c + k

private theorem bend_real (y : ℝ) : (bend.atZ (pt 2 y)).im = 0 := by
  have p : 2 * edgeP * ht = 1 + edgeP^2 := by
    rw [edgeP]
    have k : geoRad^2 = ht^2 - 1 := Real.sq_sqrt (by nlinarith only [height.1])
    linear_combination -k
  rw [bend_at,Complex.div_im,← sub_div]
  apply div_eq_zero_iff.mpr
  left
  simp only [Complex.sub_im,Complex.sub_re,Complex.I_mul_im,Complex.I_mul_re,Complex.mul_im,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im]
  linear_combination edgeP * circle_eq y + (pt 2 y).re * p

private theorem bend_positive {z : ℂ} (h : ‖z‖ < 1) (t : 0 < z.im) :
    0 < (bend.atZ z).re := by
  have nz := bend.den_ne h
  rw [bend_den] at nz
  rw [bend_at,Complex.div_re,← add_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr nz)
  have p := Hurwitz.edge_range
  have a : 0 < 1 - edgeP^2 := by nlinarith only [p.1,p.2]
  simp only [Complex.sub_im,Complex.sub_re,Complex.I_mul_im,Complex.I_mul_re,Complex.mul_im,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.I_re,Complex.I_im]
  linear_combination mul_pos t a

theorem flatten (s : Wall) : ∃ T : Motion, T.atZ (pt s (-1)) = 0 ∧
    (∀ y ∈ Atlas.interval, (T.atZ (pt s y)).im = 0) ∧ 0 < (T.atZ (pt s 1)).re := by
  fin_cases s
  · exact ⟨rayMotion t₀,ray_flat t₀ edgeQ (by linarith only [eqb.1])⟩
  · exact ⟨rayMotion 0,ray_flat 0 edgeP Hurwitz.edge_range.1⟩
  · refine ⟨bend,?_,fun y _ => bend_real y,?_⟩
    · change bend.atZ (pt 2 (endY false)) = 0
      rw [wall_endpoint,bend_at]
      change (Complex.I * edgeP - Complex.I * edgeP) / (1 - (edgeP:ℂ) * edgeP) = 0
      rw [sub_self,zero_div]
    · change 0 < (bend.atZ (pt 2 (endY true))).re
      apply bend_positive ((Atlas.radius _ _ (by simp [endY])).trans_lt (by norm_num))
      rw [wall_endpoint]
      change 0 < ((edgeQ:ℂ) * geoPhase t₀).im
      simp [Complex.mul_im,geoPhase,Complex.exp_ofReal_mul_I_im]
      exact mul_pos (by linarith only [eqb.1]) (by linarith only [st.1])

def straighten (s : Wall) : Motion := (flatten s).choose

theorem straighten_start (s : Wall) : (straighten s).atZ (pt s (-1)) = 0 :=
  (flatten s).choose_spec.1

theorem straighten_real (s : Wall) (y : ℝ) (h : y ∈ Atlas.interval) :
    ((straighten s).atZ (pt s y)).im = 0 := (flatten s).choose_spec.2.1 y h

theorem straighten_pos (s : Wall) : 0 < ((straighten s).atZ (pt s 1)).re :=
  (flatten s).choose_spec.2.2

#print axioms flatten
#print axioms straighten

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

