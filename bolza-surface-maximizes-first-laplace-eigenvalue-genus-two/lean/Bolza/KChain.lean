import JLocalBase
import GChartNorm

/-! # Wirtinger derivatives of real differentiable compositions

Splitting the outer derivative into its complex-linear and conjugate-linear
parts keeps track of which derivative of the coordinate map is conjugated.
-/
namespace Bolza.Quasi.Surface.Curv
open Poincare Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

variable {F H : ℂ → ℂ} {w : ℂ}

theorem split_fderiv (F : ℂ → ℂ) (z t : ℂ) :
    fderiv ℝ F z t = D (-I) F z * t + D I F z * conj t := by
  have e : t.re • (1:ℂ) + t.im • I = t := by
    rw [real_smul,real_smul,mul_one,re_add_im]
  conv_lhs => rw [← e]
  rw [map_add,map_smul,map_smul,real_smul,real_smul]
  apply Complex.ext <;> simp [D, mul_re,mul_im] <;> ring

theorem chain_z (hf : DifferentiableAt ℝ F (H w)) (hh : DifferentiableAt ℝ H w) :
    D (-I) (F ∘ H) w =
      D (-I) F (H w) * D (-I) H w + D I F (H w) * conj (D I H w) := by
  conv_lhs =>
    rw [D, fderiv_comp w hf hh]
    simp only [ContinuousLinearMap.comp_apply, split_fderiv F]
  simp only [D,map_add,map_mul,map_div₀,map_one,map_ofNat,conj_I]
  ring

theorem chain_bar_z (hf : DifferentiableAt ℝ F (H w)) (hh : DifferentiableAt ℝ H w) :
    D I (F ∘ H) w =
      D (-I) F (H w) * D I H w + D I F (H w) * conj (D (-I) H w) := by
  conv_lhs =>
    rw [D, fderiv_comp w hf hh]
    simp only [ContinuousLinearMap.comp_apply, split_fderiv F]
  simp only [D,map_add,map_mul,map_div₀,map_one,map_ofNat,map_neg,conj_I]
  ring

#print axioms chain_z
#print axioms chain_bar_z
end
end Bolza.Quasi.Surface.Curv
