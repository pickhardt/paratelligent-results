import MBConnection

/-! # Curvature at the center of each chart -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


namespace Cartan
open Complex Filter Topology

theorem spin (a : ℝ) :
    deriv (fun x => (a*x)/(1-x^2)) 0 = a := by
  have h := hasDerivAt_id (0:ℝ)
  have d := (h.const_mul a).div ((h.pow 2).const_sub 1) (by norm_num)
  simpa using d.deriv

theorem curl : deriv (wy ∘ path 0 1) 0 - deriv (wx ∘ path 0 I) 0 = 4 := by
  have e : wy ∘ path 0 1 = fun x : ℝ => 2*x/(1-x^2) := by
    funext x
    simp [wy,s,path,real_smul]
  have d : wx ∘ path 0 I = fun x : ℝ => -2*x/(1-x^2) := by
    funext x
    simp [wx,s,path,real_smul]
  rw [e,d,spin,spin]
  norm_num

theorem along {f g : ℂ → ℝ} (e : f =ᶠ[𝓝 0] g) (v : ℂ) :
    deriv (f ∘ path 0 v) 0 = deriv (g ∘ path 0 v) 0 := by
  have h : Tendsto (path 0 v) (𝓝 0) (𝓝 0) := by
    simpa only [path,zero_smul,add_zero] using (affine 0 v).continuousAt.tendsto
  exact (e.comp_tendsto h).deriv_eq

theorem transport {q : ℂ → ℂ} {m : ℂ} (h : DifferentiableOn ℂ q (_root_.Metric.ball 0 1))
    (e : q 0 = conj m) (sm : ‖m‖ < 1) :
    curvature (A q) (B q) * (1-‖m‖^2) = -1 := by
  have u := regular h e sm
  have x : conn (A q) (B q) (A q) =ᶠ[𝓝 0] wx := u.mono fun _ hu => hu.1
  have y : conn (A q) (B q) (B q) =ᶠ[𝓝 0] wy := u.mono fun _ hu => hu.2
  rw [curvature,along y,along x,curl,center e]
  have v : 0 < 1-‖m‖^2 := by nlinarith only [sm,norm_nonneg m]
  field_simp

#print axioms transport
end Cartan
end
end Klein.Stability.ComplexTest
