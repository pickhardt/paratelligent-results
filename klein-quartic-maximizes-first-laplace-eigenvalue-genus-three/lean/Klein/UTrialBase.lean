import UTriangleCompact
import UAngle

/-! The antiholomorphic involution interchanging the arithmetic origin
and the endpoint of the real edge in the numerical chart. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
open Column (edgeP)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

def shift : Motion where
  origin := (edgeP:ℂ)
  phase := -1
  inside := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos edge_range.1]
    exact edge_range.2
  unit := by simp

def swap (z : ℂ) := shift.atZ (conj z)

def swapDen (z : ℂ) := 1 - (edgeP:ℂ)*conj z

theorem swap_ne {z : ℂ} (hz : ‖z‖ < 1) : swapDen z ≠ 0 := by
  have h := shift.den_ne (z:=conj z) (by rwa [Complex.norm_conj])
  simpa [shift,Motion.den,swapDen,sub_eq_add_neg] using h

theorem swap_eq (z : ℂ) : swap z = ((edgeP:ℂ) - conj z) / swapDen z := by
  simp [swap,Motion.atZ,shift,swapDen,sub_eq_add_neg]

theorem swap_mul {z : ℂ} (hz : ‖z‖ < 1) :
    swap z * swapDen z = (edgeP:ℂ)-conj z := (eq_div_iff (swap_ne hz)).mp (swap_eq _)

theorem swap_maps {z : ℂ} (hz : ‖z‖ < 1) : ‖swap z‖ < 1 :=
  shift.maps (by rwa [Complex.norm_conj])

theorem swap_involution {z : ℂ} (hz : ‖z‖ < 1) : swap (swap z) = z := by
  rw [swap_eq (swap z),div_eq_iff (swap_ne (swap_maps hz)),swapDen]
  have h := congrArg (conj : ℂ → ℂ) (swap_mul hz)
  simp only [map_mul,swapDen,map_sub,map_one,Complex.conj_ofReal,starRingEnd_self_apply] at h
  linear_combination -h

theorem swap_cont : ContinuousOn swap (_root_.Metric.ball (0:ℂ) 1) := by
  have c : Continuous (fun z : ℂ => (edgeP:ℂ)-conj z) :=
    continuous_const.sub Complex.continuous_conj
  have d : Continuous swapDen := continuous_const.sub (continuous_const.mul Complex.continuous_conj)
  exact (c.continuousOn.div d.continuousOn (fun _ hx =>
    swap_ne (by simpa only [_root_.Metric.mem_ball,dist_zero_right] using hx))).congr
      (fun z _ => swap_eq z)

theorem swap_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖swapDen z‖^2 :=
  pow_pos (norm_pos_iff.mpr (swap_ne hz)) 2

theorem swap_coord {z : ℂ} (hz : ‖z‖ < 1) :
    (swap z).re * ‖swapDen z‖^2 = edgeP*(1+‖z‖^2)-(1+edgeP^2)*z.re ∧
    (swap z).im * ‖swapDen z‖^2 = (1-edgeP^2)*z.im := by
  have h : swap z * ((‖swapDen z‖^2 : ℝ):ℂ) =
      ((edgeP:ℂ)-conj z)*conj (swapDen z) := by
    rw [←Motion.mulbar,←mul_assoc,swap_mul hz]
  rw [Complex.ext_iff] at h
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,Complex.one_im,swapDen] at h
  simp only [Complex.sq_norm z,Complex.normSq_apply,swapDen]
  exact ⟨by linear_combination h.1,by linear_combination h.2⟩

theorem swap_radial {z : ℂ} (hz : ‖z‖ < 1) :
    (1+‖swap z‖^2)*‖swapDen z‖^2 =
      (1+edgeP^2)*(1+‖z‖^2)-4*edgeP*z.re := by
  rw [add_mul,one_mul,←mul_pow,←norm_mul,swap_mul hz,swapDen]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
  ring

#print axioms swap_cont
#print axioms swap_involution
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

