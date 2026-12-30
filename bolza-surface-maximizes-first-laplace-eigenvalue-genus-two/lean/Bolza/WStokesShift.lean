import WStokesChain
import WStokesCenter

/-! # Differentiating the one-form transition

The second derivative of a recentering map exactly cancels the connection
term in the raising operator. Its metric scale cancels in the lowering
operator. -/
namespace Bolza.Poincare
open Tube Complex Metric Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {z r : ℂ}

theorem shift_diff (h : z ∈ ball (0:ℂ) 1) (r : ℂ) :
    DifferentiableAt ℂ (shift z r) z :=
  ((((hasDerivAt_id' z).sub_const z).div
    (((hasDerivAt_id' z).const_mul (star z)).const_sub 1)
    (shift_denom h h)).const_mul r).differentiableAt

theorem shift_two (h : z ∈ ball (0:ℂ) 1) (r : ℂ) :
    HasDerivAt (deriv (shift z r)) (connection z * deriv (shift z r) z) z := by
  have e : deriv (shift z r) =ᶠ[𝓝 z] fun w => (r * gap z) / (1 - star z * w)^2 := by
    filter_upwards [isOpen_ball.mem_nhds h] with w hw
    have k := (((hasDerivAt_id' w).sub_const z).div
      (((hasDerivAt_id' w).const_mul (star z)).const_sub 1)
      (shift_denom h hw)).const_mul r
    unfold shift
    rw [k.deriv,gap,Complex.star_def]
    ring
  have g := (hasDerivAt_const z (r * gap z)).div
    ((((hasDerivAt_id' z).const_mul (star z)).const_sub 1).pow 2)
    (pow_ne_zero 2 (shift_denom h h))
  rw [deriv_shift h,connection]
  convert g.congr_of_eventuallyEq e using 1
  have m : 1 - star z * z = gap z := by rw [gap,mul_comm]; rfl
  have hg := gap_ne (show ‖z‖ < 1 by simpa only [mem_ball,dist_zero_right] using h)
  rw [m,Complex.star_def]
  field_simp
  ring

theorem one_form_transition {f g : ℂ → ℂ}
    (h : z ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1) (hg : DifferentiableAt ℝ g 0)
    (k : f =ᶠ[𝓝 z] fun w => deriv (shift z r) w * g (shift z r w)) :
    lower f z = lower g 0 ∧ adj2 f z = deriv (shift z r) z ^ 2 * adj2 g 0 := by
  let u := shift z r
  have a : u z = 0 := shift_zero _ _
  have j : DifferentiableAt ℝ g (u z) := a.symm ▸ hg
  have t : DifferentiableAt ℂ u z := shift_diff h _
  have l := shift_two h r
  have m : DifferentiableAt ℂ (deriv u) z := l.differentiableAt
  have b (v : ℂ) : D v f z = D v (fun w => deriv u w * (g ∘ u) w) z := by
    unfold D
    rw [k.fderiv_eq]
    rfl
  have s : metricInv z * deriv u z * conj (deriv u z) = metricInv 0 := shift_metric h hr
  have w : deriv (deriv u) z = connection z * deriv u z := l.deriv
  have q : f z = deriv u z * g (u z) := k.self_of_nhds
  constructor
  · rw [lower,lower,b I,D_mul I (m.restrictScalars ℝ) (j.comp z (t.restrictScalars ℝ)),
      chain_bar t j,bar_hol m,a,← s]
    ring
  · rw [adj2,adj2,q,b (-I),D_mul (-I) (m.restrictScalars ℝ) (j.comp z (t.restrictScalars ℝ)),
      chain_hol t j,hol_hol m,w,Function.comp_apply,a,show connection 0 = 0 by simp [connection]]
    change _ = deriv u z ^ 2 * _
    ring

#print axioms one_form_transition
end
end Bolza.Poincare
