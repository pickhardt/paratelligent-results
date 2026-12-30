import XDisk

/-! # The exponential coordinate on a conformal strip

The vertical coordinate agrees with the identity for |y| ≤ 1 and
vanishes for |y| ≥ 3/2. The exponential therefore stays in the right
half-plane. Composing with the Cayley map gives a smooth disk coordinate
on the entire parameter plane without changing it near the collar. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

namespace Strip
open Real

def height (y : ℝ) := y * smoothTransition (3 + 2*y) * smoothTransition (3 - 2*y)

theorem height_smooth : ContDiff ℝ 2 height := by
  have l : ContDiff ℝ 2 (fun y : ℝ => 3 + 2*y) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have r : ContDiff ℝ 2 (fun y : ℝ => 3 - 2*y) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact (contDiff_id.mul (smoothTransition.contDiff.comp l)).mul
    (smoothTransition.contDiff.comp r)

theorem height_core {y : ℝ} (hy : |y| ≤ 1) : height y = y := by
  obtain ⟨a,b⟩ := abs_le.mp hy
  rw [height,smoothTransition.one_of_one_le (by linarith only [a]),
    smoothTransition.one_of_one_le (by linarith only [b]),mul_one,mul_one]

theorem height_bound (y : ℝ) : |height y| < π / 2 := by
  by_cases l : 3 + 2*y ≤ 0
  · rw [height,smoothTransition.zero_of_nonpos l,mul_zero,zero_mul,abs_zero]
    exact half_pos pi_pos
  by_cases r : 3 - 2*y ≤ 0
  · rw [height,smoothTransition.zero_of_nonpos r,mul_zero,abs_zero]
    exact half_pos pi_pos
  have h : |y| < π/2 := abs_lt.mpr ⟨by linarith only [l,pi_gt_three],
    by linarith only [r,pi_gt_three]⟩
  rw [height,abs_mul,abs_mul,abs_of_nonneg (smoothTransition.nonneg _),
    abs_of_nonneg (smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (smoothTransition.nonneg _))
    (smoothTransition.le_one _)).trans_lt
      ((mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans_lt h)

theorem core {x : StripPoint} (h : x ∈ rect) : |x.2| < 1 := by
  rw [abs_of_nonneg h.2.1]
  apply h.2.2.trans_lt
  unfold width
  linarith only [arctan_lt_pi_div_two (sinh 0.98),pi_lt_four]

def argument : StripPoint →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem argument_apply (x : StripPoint) : argument x = (x.1:ℂ) + Complex.I * x.2 := rfl

def E (x : StripPoint) := Complex.exp (argument (x.1,height x.2))

theorem E_smooth : ContDiff ℝ 2 E :=
  Complex.contDiff_exp.comp (argument.contDiff.comp
    (contDiff_fst.prodMk (height_smooth.comp contDiff_snd)))

theorem E_pos (x : StripPoint) : 0 < (E x).re := by
  rw [E,Complex.exp_re]
  have h : (argument (x.1,height x.2)).im = height x.2 := by simp [argument_apply]
  rw [h]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp (height_bound _)))

theorem E_ne (x : StripPoint) : E x + 1 ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at e
  linarith only [e,E_pos x]

theorem gap (z : ℂ) : ‖z + 1‖^2 - ‖z - 1‖^2 = 4*z.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

def raw (z : ℂ) := (Complex.exp z - 1)/(Complex.exp z + 1)

theorem raw_deriv {z : ℂ} (h : Complex.exp z + 1 ≠ 0) :
    HasDerivAt raw (2 * Complex.exp z / (Complex.exp z + 1)^2) z := by
  have t := Complex.hasDerivAt_exp z
  have k := (t.sub_const 1).div (t.add_const 1) h
  convert k using 1
  ring

end Strip
open Strip

def W (x : StripPoint) := (E x - 1)/(E x + 1)

theorem W_inside (x : StripPoint) : ‖W x‖ < 1 := by
  rw [W,norm_div]
  apply (div_lt_one (norm_pos_iff.mpr (E_ne x))).mpr
  nlinarith only [gap (E x),E_pos x,norm_nonneg (E x + 1),norm_nonneg (E x - 1)]

theorem W_smooth : ContDiff ℝ 2 W := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h : ContDiffAt ℂ 2 (fun z : ℂ => (z-1)/(z+1)) (E x) :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const) (E_ne x)
  exact (h.restrict_scalars ℝ).comp x E_smooth.contDiffAt

theorem W_core {x : StripPoint} (h : |x.2| ≤ 1) :
    W x = raw (argument x) := by
  simp only [W,E,height_core h,Prod.mk.eta,raw]

theorem W_axis (s : ℝ) :
    W (s,0) = ((Real.exp s - 1)/(Real.exp s + 1) : ℝ) := by
  rw [W_core (by simp),raw,argument_apply]
  simp [Complex.ofReal_exp]

#print axioms W_inside
#print axioms W_smooth
#print axioms W_axis
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
