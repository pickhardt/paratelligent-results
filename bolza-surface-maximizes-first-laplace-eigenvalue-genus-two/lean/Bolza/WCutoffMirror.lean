import WAreaLens
import WCutoffLens

/-! # The reflected quadratic row in a common frame

The differential of the circular mirror is determined by its action
on the midpoint coordinate. Pulling back the neighboring polynomial
on that tangent gives precisely the second term of the error checked
on the reference lens. -/
namespace Bolza.Quasi.Weight
open Mirror Mirrors Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

def eval (i : ℕ) (z u : ℂ) : ℂ :=
  Q.component (fun n => z^n) i * u^2

def acrossValue (i : ℕ) (z u : ℂ) : ℂ :=
  let v := star (eval (2-i) (circle z) (fderiv ℝ circle z u))
  if i = 1 then -v else v

private theorem circle_diff {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℝ circle z := by
  have c : DifferentiableAt ℝ (fun w : ℂ => star w) z := Complex.conjCLE.differentiableAt
  unfold circle
  simp only [div_eq_mul_inv]
  exact (c.const_sub _).mul (((c.const_mul _).const_sub _).inv (circle_den hz))

private theorem real_tangent {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) :
    fderiv ℝ mobius w u = deriv mobius w * u := by
  rw [((mobius_deriv hw).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact fderiv_eq_deriv_mul

theorem circle_tangent {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) :
    fderiv ℝ circle (mobius w) (deriv mobius w * u) =
      deriv mobius (-star w) * (-star u) := by
  have hm : ‖mobius w‖ < 1 :=
    (sq_lt_one_iff₀ (norm_nonneg _)).mp
      (sub_pos.mp ((mobius_metric hw).2 ▸
        mul_pos (mobius_metric hw).1 (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hw (by decide)))))
  let S : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap
  have hs : ‖S w‖ < 1 := by
    change ‖-star w‖ < 1
    simpa using hw
  have eq : circle ∘ mobius =ᶠ[𝓝 w] mobius ∘ S := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hw)] with z hz
    exact Broad.reflect hz
  have k := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) (eq.fderiv_eq (𝕜:=ℝ))
  dsimp only at k
  rw [fderiv_comp w (circle_diff hm) ((mobius_deriv hw).differentiableAt.restrictScalars ℝ),
    fderiv_comp w ((mobius_deriv hs).differentiableAt.restrictScalars ℝ) S.differentiableAt,
    S.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    real_tangent hw,real_tangent hs] at k
  exact k

private theorem eval_atlas (i : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) :
    eval i (mobius w) (deriv mobius w * u) = Q.atlas i w * u^2 := by
  rw [eval,Q.pullback i hw,Q.component_eval,mul_pow,mul_assoc]

private theorem reflected_atlas (i : ℕ) {w : ℂ} (hw : ‖w‖ < 1) (u : ℂ) :
    acrossValue i (mobius w) (deriv mobius w * u) = reflected i w * u^2 := by
  have h : ‖-star w‖ < 1 := by simpa using hw
  unfold acrossValue reflected
  rw [circle_tangent hw,Broad.reflect hw,eval_atlas _ h]
  simp only [star_mul',star_pow,star_neg,star_star,neg_sq]
  split <;> ring

theorem Aligned.across (i : Fin 3) (R : ℂ ≃ₗᵢ[ℝ] ℂ) {z u : ℂ}
    (h : ‖z‖^2 ≤ 0.23) (k : ‖circle z‖^2 ≤ 0.23) (t : Tangent z u) :
    Aligned (R (eval i.val z u)) (R (acrossValue i.val z u)) := by
  have hz : ‖z‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg _)).mp (by linarith only [h])
  obtain ⟨w,hw,rfl,eq⟩ := Broad.midpoint_coord hz
  let v := u / deriv mobius w
  have e : deriv mobius w * v = u :=
    mul_div_cancel₀ _ (norm_pos_iff.mp (mobius_metric hw).1)
  have hv : Tangent w v := (tangent_iff hw).mpr (by rw [e]; exact t)
  refine Or.inr ⟨i,w,v,R,hw,h,by rw [eq]; exact k,hv,?_,?_⟩
  · rw [← eval_atlas _ hw,e]
  · rw [← reflected_atlas _ hw,e]

#print axioms circle_tangent
#print axioms Aligned.across
end
end Bolza.Quasi.Weight
