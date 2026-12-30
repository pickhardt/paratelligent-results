import XArcs
import NTRadius
import VTrial

/-! # The measure of the cut

A geometric side can be approached from either incident face. The two
restrictions in σ retain this multiplicity even after the orientation
has been forgotten. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

def σ : Measure Sides :=
  ν.restrict {p | selected false p} + ν.restrict {p | selected true p}

instance : IsFiniteMeasure σ := by unfold σ; infer_instance

def sidePoint (p : Sides) : ℂ := pt p.1.1 p.2

theorem sidePoint_radius (p : Sides) : ‖sidePoint p‖ ≤ 0.301 :=
  Glass.pointRadius _ _ (abs_le.mpr p.2.property)

theorem sidePoint_onPort (b : Fin 36) {y : ℝ} (h : y ∈ Atlas.interval) :
    sidePoint (onPort b y) = pt (Glass.wallAt b) y := by
  rw [onPort_val _ h]
  rfl

open Klein.Column in
theorem sidePoint_cont : Continuous sidePoint := by
  have h (s : Wall) : Continuous (pt s) := by
    unfold pt
    fin_cases s <;> simp [pt,Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  apply continuous_prod_of_discrete_left.mpr
  intro e
  exact (h e.1).comp continuous_subtype_val

theorem σ_integrable (f : ℂ → ℝ) (h : Continuous f) :
    Integrable (fun p => f (sidePoint p)) σ :=
  (h.comp sidePoint_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem σ_integral (f : ℂ → ℝ) (h : Continuous f) :
    (∫ p, f (sidePoint p) ∂σ) =
      ∑ r : Bool, ∫ p in {p | selected r p}, f (sidePoint p) ∂ν := by
  have i : Integrable (fun p => f (sidePoint p)) ν :=
    (h.comp sidePoint_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [σ,integral_add_measure i.restrict i.restrict,Fintype.sum_bool,add_comm]

theorem σ_length : σ.real Set.univ = ∑ b : Fin 36, Atlas.length (Glass.wallAt b) := by
  have h := (σ_integral (fun _ => 1) continuous_const).trans
    (sum_picked (fun _ _ => (1:ℝ)) (fun _ => integrable_const _))
  simp only [integral_const,smul_eq_mul,mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [picked,smul_eq_mul,mul_one,Glass.jac]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  rfl

theorem trial_gradient_cont : Continuous Tiles.gradient := by
  have d (i : Bool) : Continuous (fun z => partialD z i) := by
    have e : (fun z => partialD z i) = fun z => fderiv ℝ F z (Jet.direction i) := by
      rw [← true_first]
      funext z
      have t := columnSmooth.differentiable (by norm_num) z
      exact (t.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z (Jet.direction i)) (by simp)).deriv
    rw [e]
    have t : ContDiff ℝ 1 (fderiv ℝ F) := columnSmooth.fderiv_right (by norm_num)
    exact t.continuous.clm_apply continuous_const
  have c : Continuous factor := by unfold factor; fun_prop
  exact (c.pow 2).mul (((d false).norm.pow 2).add ((d true).norm.pow 2))

theorem trial_gradient_integrable : Integrable (fun p => Tiles.gradient (sidePoint p)) σ :=
  σ_integrable _ trial_gradient_cont

#print axioms σ_length
#print axioms σ_integral
#print axioms sidePoint_radius
#print axioms trial_gradient_integrable


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

