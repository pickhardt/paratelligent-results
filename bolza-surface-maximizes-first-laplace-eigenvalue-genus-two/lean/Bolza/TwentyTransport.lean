import TwentyMinimum

/-! # Transporting disk symmetries to every centered chart

Move both the source and the target center to zero. A change of chart
in the universal disk introduces two rotations. Their composition with
the centered orthogonal map gives the surface action at each center. -/
namespace Bolza.Quasi.Mirrors
open Metric
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

def rotate (r : ℂ) (hr : ‖r‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := r*z
  invFun z := r⁻¹*z
  left_inv _ := inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)) _
  right_inv _ := mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (hr.trans_ne one_ne_zero)) _
  map_add' := mul_add r
  map_smul' _ _ := by simp; ring
  norm_map' z := by change ‖r*z‖ = ‖z‖; rw [norm_mul,hr,one_mul]

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

theorem transport (centered : Tube.Centered p) {x : X} {g : X → X} (T : ℂ → ℂ)
    (inside : ∀ z : ℂ, ‖z‖ < 1 → ‖T z‖ < 1)
    (cov : ∀ z, ‖z‖ < 1 → g (p x z) = p x (T z))
    (change : ∀ z, ‖z‖ < 1 → ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w, ‖w‖ < 1 →
      (T w - T z)/(1-star (T z)*T w) = A ((w-z)/(1-star z*w))) (y : X) :
    ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w, ‖w‖ < 1 → g (p y w) = p (g y) (A w) := by
  obtain ⟨z,hz,rfl⟩ := onto_center centered x y
  have mz : z ∈ ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
  have mt (w : ℂ) (hw : ‖w‖ < 1) : T w ∈ ball (0:ℂ) 1 := by
    simpa only [mem_ball,dist_zero_right] using inside w hw
  obtain ⟨r,hr,src⟩ := centered.move x z mz
  obtain ⟨s,hs,tgt⟩ := centered.move x (T z) (mt z hz)
  obtain ⟨A,hA⟩ := change z hz
  refine ⟨((rotate r hr).symm.trans A).trans (rotate s hs),?_⟩
  intro v hv
  obtain ⟨w,mw,rfl⟩ := (Tube.shift_bij mz hr).surjOn
    (show v ∈ ball (0:ℂ) 1 by simpa only [mem_ball,dist_zero_right] using hv)
  have hw : ‖w‖ < 1 := by simpa only [mem_ball,dist_zero_right] using mw
  change g (p (p x z) (r * _)) = p (g (p x z))
    (s * A ((rotate r hr).symm (rotate r hr ((w-z)/(1-star z*w)))))
  rw [src w mw, cov w hw, cov z hz,LinearIsometryEquiv.symm_apply_apply,← hA w hw,tgt _ (mt w hw)]

#print axioms rotate
#print axioms transport
end
end Bolza.Quasi.Mirrors
