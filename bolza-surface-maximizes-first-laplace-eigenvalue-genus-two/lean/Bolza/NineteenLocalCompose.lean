import NineteenJet
import RadialCutoff
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Applying the scalar chain rule to the radial cutoff -/
namespace Bolza.Quasi.Lens
open Radial Filter Topology
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000

variable {H H₁ H₂ : ℝ → ℝ} {f : ℂ → ℝ} {j : Jet}

private theorem dir_outer (a : ∀ t, HasDerivAt H (H₁ t) t)
    {x : ℂ} (h : DifferentiableAt ℝ f x) (v : ℂ) :
    dir v (H ∘ f) x = H₁ (f x) * dir v f x := by
  rw [dir,((a _).comp_hasFDerivAt x h.hasFDerivAt).fderiv]
  rfl

private theorem dir₂_outer (a : ∀ t, HasDerivAt H (H₁ t) t)
    (b : ∀ t, HasDerivAt H₁ (H₂ t) t)
    (h : ContDiffAt ℝ 2 f 0) (v : ℂ) :
    dir v (dir v (H ∘ f)) 0 =
      H₁ (f 0) * dir v (dir v f) 0 + H₂ (f 0) * (dir v f 0)^2 := by
  have g : dir v (H ∘ f) =ᶠ[𝓝 0] fun z => (H₁ ∘ f) z * dir v f z := by
    filter_upwards [h.eventually (by norm_num)] with z hz
    exact dir_outer a (hz.differentiableAt (by norm_num)) _
  have d := h.differentiableAt (by norm_num)
  have k := (b _).differentiableAt.comp (0:ℂ) d
  rw [(dir_congr v g).eq_of_nhds,dir_mul _ k (dir_diff v h),dir_outer b d]
  simp only [Function.comp_apply]
  ring

theorem AtJet.compose (x : AtJet f j) (smooth : ContDiff ℝ 2 H)
    (a : ∀ t, HasDerivAt H (H₁ t) t) (b : ∀ t, HasDerivAt H₁ (H₂ t) t) :
    AtJet (H ∘ f) ⟨H j.v,H₁ j.v • j.g,H₁ j.v*j.l-H₂ j.v*‖j.g‖^2⟩ := by
  obtain ⟨h,rfl⟩ := x
  refine ⟨smooth.contDiffAt.comp 0 h,?_⟩
  simp only [chartJet,Function.comp_apply,dir₂_outer a b h,
    dir_outer a (h.differentiableAt (by norm_num)),Jet.mk.injEq,true_and]
  constructor
  · apply Complex.ext <;> simp [Complex.real_smul]
  · rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only
    ring

def ramp (t : ℝ) := quintic ((t-0.17)/0.06)
def ramp₁ (t : ℝ) := d1 ((t-0.17)/0.06)/0.06
def ramp₂ (t : ℝ) := d2 ((t-0.17)/0.06)/0.06^2

theorem ramp_deriv (t : ℝ) : HasDerivAt ramp (ramp₁ t) t := by
  unfold ramp ramp₁
  convert (quintic_deriv _).comp t (((hasDerivAt_id' t).sub_const (0.17:ℝ)).div_const 0.06) using 1
  ring

theorem ramp₁_deriv (t : ℝ) : HasDerivAt ramp₁ (ramp₂ t) t := by
  unfold ramp₁ ramp₂
  convert ((d1_deriv _).comp t (((hasDerivAt_id' t).sub_const (0.17:ℝ)).div_const 0.06)).div_const
    (0.06:ℝ) using 1
  ring

theorem ramp_smooth : ContDiff ℝ 2 ramp := by
  have h : ContDiff ℝ 2 (fun t : ℝ => (t - 0.17)/0.06) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact ((contDiff_const.sub h).pow 3).mul
    ((contDiff_const.add (contDiff_const.mul h)).add (contDiff_const.mul (h.pow 2)))

#print axioms AtJet.compose
end
end Bolza.Quasi.Lens
