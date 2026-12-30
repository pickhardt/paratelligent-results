import KLogBase

/-! # The radial term in the logarithmic trace

When a map sends the center to itself, the differential of its radial
factor vanishes. The mixed derivative of that factor consequently
accounts for the entire trace of its logarithm. -/
namespace Bolza.Quasi.Surface.Curv
open Complex Filter Topology Poincare GreenDisk
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

variable {H : ℂ → ℂ}

private theorem conjugate_D (k : ℂ) {z : ℂ} (h : DifferentiableAt ℝ H z) :
    D (conj k) (conjCLE ∘ H) z = conj (D k H z) := by
  unfold D
  rw [fderiv_comp z conjCLE.differentiableAt h,conjCLE.fderiv]
  simp [map_add,map_mul,map_ofNat]

private theorem mixed_gap (h : ContDiffAt ℝ 2 H 0) (e : H 0 = 0) :
    D (-I) (D I (fun z => gap (H z))) 0 =
      -(((‖D (-I) H 0‖^2 + ‖D I H 0‖^2 : ℝ) : ℂ)) := by
  let J := conjCLE ∘ H
  have j : ContDiffAt ℝ 2 J 0 := conjCLE.contDiff.contDiffAt.comp 0 h
  have a : D I (fun z => gap (H z)) =ᶠ[𝓝 0]
      fun z => 0 - (H z * D I J z + J z * D I H z) := by
    filter_upwards [h.eventually (by norm_num),j.eventually (by norm_num)] with z hh hj
    have dh := hh.differentiableAt (by norm_num)
    have dj := hj.differentiableAt (by norm_num)
    change D I (fun z => 1 - H z * J z) z = _
    rw [D_sub I (differentiableAt_const _) (dh.mul dj),D_mul I dh dj,D_const]
  have dh := h.differentiableAt (by norm_num)
  have dj := j.differentiableAt (by norm_num)
  have b : D I J 0 = conj (D (-I) H 0) := by
    simpa only [map_neg,conj_I,neg_neg] using conjugate_D (-I) dh
  have c : D (-I) J 0 = conj (D I H 0) := by
    simpa only [conj_I] using conjugate_D I dh
  have add (f g : ℂ → ℂ) (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
      D (-I) (fun z => f z + g z) 0 = D (-I) f 0 + D (-I) g 0 := by
    simp only [D,fderiv_add hf hg,ContinuousLinearMap.add_apply]
    ring
  rw [Crossing.DiskOps.D_at _ a,
    D_sub (-I) (differentiableAt_const _) ((dh.mul (D_diff I j)).add (dj.mul (D_diff I h))),
    add _ _ (dh.mul (D_diff I j)) (dj.mul (D_diff I h)),
    D_mul (-I) dh (D_diff I j),D_mul (-I) dj (D_diff I h),
    D_const,b,c,e,show J 0 = 0 by simp [J,e],
    zero_mul,zero_mul,zero_add,zero_add,mul_comm (conj _),
    Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,Complex.ofReal_add,zero_sub]

theorem gap_trace (h : ContDiffAt ℝ 2 H 0) (e : H 0 = 0) :
    GreenDisk.trace (fun z => Real.log ‖gap (H z)‖) =
      -4 * (‖D (-I) H 0‖^2 + ‖D I H 0‖^2) := by
  let g := fun z => gap (H z)
  have g₀ : g 0 = 1 := by simp [g,e,gap]
  have n := g₀.trans_ne one_ne_zero
  have j : ContDiffAt ℝ 2 (conjCLE ∘ H) 0 := conjCLE.contDiff.contDiffAt.comp 0 h
  have s : ContDiffAt ℝ 2 g 0 := contDiffAt_const.sub (h.mul j)
  have d : D I g 0 = 0 := by
    have dh := h.differentiableAt (by norm_num)
    have dj := j.differentiableAt (by norm_num)
    change D I (fun z => 1 - H z * (conjCLE ∘ H) z) 0 = _
    rw [D_sub I (differentiableAt_const _) (dh.mul dj),D_mul I dh dj,D_const]
    simp [e]
  rw [log_trace s n]
  simp only [div_eq_mul_inv]
  rw [D_mul (-I) (D_diff I s) ((s.differentiableAt (by norm_num)).inv n),
    d,g₀,inv_one,zero_mul,one_mul,zero_add,mixed_gap h e,Complex.neg_re,Complex.ofReal_re]
  ring

#print axioms gap_trace
#print axioms log_trace
end
end Bolza.Quasi.Surface.Curv
