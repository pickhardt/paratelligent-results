import JBFlux
/-! # The two banks of the cut surface

Use one directed normal. On one side it points outward, on the
other inward. A single bilinear integration by parts identity implies
both the jump-average broken energy and the Green formula against
a global test. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B}

structure Domain (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure S) (ν : Measure B) where
  u : H →ₗ[ℝ] H
  d : H →ₗ[ℝ] H
  dd : H →ₗ[ℝ] H
  lap : H →ₗ[ℝ] H
  p : H →ₗ[ℝ] H
  q : H →ₗ[ℝ] H
  left : H →ₗ[ℝ] H
  right : H →ₗ[ℝ] H
  nl : H →ₗ[ℝ] H
  nr : H →ₗ[ℝ] H
  pythagoras : ∀ x, ‖p x‖^2 = ‖left x‖^2 + ‖right x‖^2
  frame : ∀ x, ‖nl x‖^2 + ‖nr x‖^2 ≤ ‖q x‖^2
  pole : Pole S B
  scalar : ∀ x, Divergence μ ν pole (u x) (d x) (p x)
  gradient : ∀ x, Divergence μ ν pole (d x) (dd x) (q x)
  parts : ∀ x y, ⟪d x,d y⟫ = ⟪lap x,u y⟫ + ⟪nl x,left y⟫ - ⟪nr x,right y⟫
  bochner : ∀ x, left x = right x → nl x = nr x → ‖dd x‖^2 = ‖lap x‖^2 + ‖d x‖^2

theorem avg_bound {x y z : H} (h : ‖x‖^2+‖y‖^2 ≤ ‖z‖^2) :
    ‖(1/2:ℝ) • (x+y)‖ ≤ ‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have a : ‖x‖ + ‖y‖ ≤ 2*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h,sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖z‖]
  linarith only [a,norm_add_le x y]

theorem pairBanks (x y v w : H) : ⟪x,v⟫-⟪y,w⟫ =
    ⟪x-y,(1/2:ℝ) • (v+w)⟫ + ⟪v-w,(1/2:ℝ) • (x+y)⟫ := by
  rw [← real_inner_comm (v-w)]
  simp only [real_inner_smul_right,real_inner_smul_left,inner_add_right,
    inner_add_left,inner_sub_right,inner_sub_left]
  ring

namespace Domain
variable (a : Domain H μ ν)

def calculus : Calculus H where
  u := a.u
  d := a.d
  dd := a.dd
  lap := a.lap
  p := a.p
  q := a.q
  jump := a.left-a.right
  normal := a.nl-a.nr
  avg := (1/2:ℝ) • (a.left+a.right)
  avgN := (1/2:ℝ) • (a.nl+a.nr)
  avg_le x := avg_bound (a.pythagoras x).ge
  avgN_le x := avg_bound (a.frame x)
  flux x := (a.scalar x).flux
  fluxD x := (a.gradient x).flux
  broken x := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply]
    rw [← real_inner_self_eq_norm_sq,a.parts]
    linarith only [pairBanks (a.nl x) (a.nr x) (a.left x) (a.right x)]
  green x y hy hn := by
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,sub_eq_zero] at hy hn ⊢
    have u := a.parts x y
    have v := a.parts y x
    rw [← real_inner_comm (a.d y),← real_inner_comm (a.lap y),← real_inner_comm (a.nl y),
      ← real_inner_comm (a.nr y)] at v
    rw [hy] at u
    rw [hn] at v
    rw [hy,hn]
    simp only [inner_sub_left,real_inner_smul_right,inner_add_right]
    linarith only [u,v]
  bochner x h k := a.bochner x (sub_eq_zero.mp h) (sub_eq_zero.mp k)

#print axioms calculus
end Domain
end Tiles
end
end Klein.Stability
