import RCuBase
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The antiholomorphic derivative of a radial cutoff

A holomorphic primitive contributes nothing to the antiholomorphic
component except through the varying cutoff. The Jacobian of the
coordinate change clears the conjugate inverse derivative.
-/
namespace Bolza.Geo.Pole
open PeriodSym.Curve Complex
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

private theorem norm_diff {t : ℂ} (ht : t ≠ 0) :
    DifferentiableAt ℝ (fun z : ℂ => ‖z‖) t :=
  (differentiableAt_id (𝕜:=ℝ) (x:=t)).norm ℝ ht

private theorem norm_eval {t : ℂ} (ht : t ≠ 0) (v : ℂ) :
    fderiv ℝ (fun z : ℂ => ‖z‖) t v = (t * conj v).re / ‖t‖ := by
  have hn := (hasStrictFDerivAt_norm_sq t).hasFDerivAt.fderiv
  simp only [sq] at hn
  rw [fderiv_mul (norm_diff ht) (norm_diff ht)] at hn
  have hv := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hn
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,two_smul,innerSL_apply,real_inner_comm t v,Complex.inner] at hv
  apply (eq_div_iff (norm_ne_zero_iff.mpr ht)).2
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hv ⊢
  linarith only [hv]

private theorem scalar_eval (d : ContDiffBump (0:ℝ)) (G : ℂ → ℂ) {t : ℂ}
    (ht : t ≠ 0) (hG : AnalyticAt ℂ G t) (v : ℂ) :
    fderiv ℝ (fun z : ℂ => d ‖z‖ • G z) t v =
      (d ‖t‖:ℂ) * (v * deriv G t) +
      ofReal (deriv (fun s : ℝ => d s) ‖t‖) * ((t * conj v).re / (‖t‖:ℂ)) * G t := by
  let n := fun z : ℂ => ‖z‖
  have hd : DifferentiableAt ℝ (fun s : ℝ => d s) (n t) :=
    (d.contDiff (n:=1)).differentiable (by simp) _
  have dg := hG.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have ev : fderiv ℝ G t v = v * deriv G t := by rw [dg.fderiv]; rfl
  change fderiv ℝ (fun z : ℂ => ((fun s : ℝ => d s) ∘ n) z • G z) t v = _
  rw [fderiv_smul (hd.comp t (norm_diff ht)) dg.differentiableAt,
    fderiv_comp t hd (norm_diff ht),hd.hasDerivAt.hasFDerivAt.fderiv]
  simp only [Function.comp_apply,n,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ev,ContinuousLinearMap.one_apply,
    norm_eval ht,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div]
  ring

private theorem anti_cut (d : ContDiffBump (0:ℝ)) (G : ℂ → ℂ) {t : ℂ}
    (ht : t ≠ 0) (hG : AnalyticAt ℂ G t) (v : ℂ) :
    fderiv ℝ (fun z : ℂ => d ‖z‖ • G z) t v +
      I * fderiv ℝ (fun z : ℂ => d ‖z‖ • G z) t (v*I) =
      ofReal (deriv (fun s : ℝ => d s) ‖t‖) * (t / (‖t‖:ℂ)) * G t * conj v := by
  have e : (t * conj (v*I)).re = (t * conj v).im := by
    rw [map_mul,conj_I,←mul_assoc,mul_neg,neg_re,mul_I_re,neg_neg]
  rw [scalar_eval d G ht hG,scalar_eval d G ht hG,e]
  linear_combination (↑(d ‖t‖) * v * deriv G t) * I_sq +
    (ofReal (deriv (fun s : ℝ => d s) ‖t‖) * G t / (‖t‖:ℂ)) * (re_add_im (t * conj v))

theorem anti_chain (α : TangentForm) (r : Point) (d : ContDiffBump (0:ℝ))
    (G : ℂ → ℂ) (t u c : ℂ) (ht : t ≠ 0) (hG : AnalyticAt ℂ G t)
    (h : ∀ v : ℂ, α r (u * v) =
       u * v * c - fderiv ℝ (fun z : ℂ => d ‖z‖ • G z) t v) :
    anti α r * (‖u‖^2 : ℝ) =
      - (ofReal (deriv (fun s : ℝ => d s) ‖t‖) * (t / (‖t‖:ℂ)) * G t * u) / 2 := by
  by_cases hu : u = 0
  · simp [hu]
  have e := h u⁻¹
  have j := h (u⁻¹ * I)
  rw [mul_inv_cancel₀ hu,one_mul] at e
  rw [mul_inv_cancel_left₀ hu] at j
  have fact : conj u⁻¹ * (↑(‖u‖^2 : ℝ):ℂ) = u := by
    rw [← normSq_eq_norm_sq,← mul_conj,map_inv₀,mul_comm u,
      inv_mul_cancel_left₀ (by simpa using hu)]
  rw [anti,e,j]
  have a := anti_cut d G ht hG u⁻¹
  linear_combination (c * ↑(‖u‖^2 : ℝ) / 2) * I_sq -
    (↑(‖u‖^2 : ℝ) / 2) * a -
    (ofReal (deriv (fun s : ℝ => d s) ‖t‖) * (t / (‖t‖:ℂ)) * G t / 2) * fact

#print axioms anti_chain
end
end Bolza.Geo.Pole
