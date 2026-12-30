import ZRegular

/-! # Gaussian curvature of the rescaled coframe
Differentiating the connection requires only a germ at the disk center. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric

namespace Conformal
open ComplexTest.Cartan
variable {a b p : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}

variable {q : ℂ → ℂ} {m : ℂ}

private theorem spin_diff (n : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => (n*t)/(1-t^2)) 0 :=
  ((differentiableAt_id'.const_mul n).div
    (differentiableAt_const (1:ℝ) |>.sub (differentiableAt_id'.pow 2)) (by norm_num))

theorem scaled_curvature (h : DifferentiableOn ℂ q (ball 0 1))
    (e : q 0 = conj m) (sm : ‖m‖ < 1) (d : ContDiffAt ℝ 2 u 0) :
    curvature (scaled u (Cartan.A q)) (scaled u (Cartan.B q)) =
      (curvature (Cartan.A q) (Cartan.B q) - traceLap u (Cartan.A q) (Cartan.B q)) / Real.exp (u 0)^2 := by
  obtain ⟨ha,hb,nz,tor⟩ := center_data h e sm
  have co := conn_local h e sm d
  have x : conn (scaled u (Cartan.A q)) (scaled u (Cartan.B q)) (scaled u (Cartan.A q)) =ᶠ[𝓝 0]
      wx + spinTerm u (Cartan.A q) (Cartan.B q) (Cartan.A q) := co.mono fun _ t => t.1
  have y : conn (scaled u (Cartan.A q)) (scaled u (Cartan.B q)) (scaled u (Cartan.B q)) =ᶠ[𝓝 0]
      wy + spinTerm u (Cartan.A q) (Cartan.B q) (Cartan.B q) := co.mono fun _ t => t.2
  have p := slope_diff d (vx_diff ha hb nz)
  have r := slope_diff d (vy_diff ha hb nz)

  have dy : DifferentiableAt ℝ (wy ∘ Cartan.path 0 1) 0 := by
    rw [show wy ∘ Cartan.path 0 1 = fun t : ℝ => 2*t/(1-t^2) by
      funext t; simp [wy,Cartan.s,Cartan.path,Complex.real_smul]]
    exact spin_diff _
  have dx : DifferentiableAt ℝ (wx ∘ Cartan.path 0 Complex.I) 0 := by
    rw [show wx ∘ Cartan.path 0 Complex.I = fun t : ℝ => -2*t/(1-t^2) by
      funext t; simp [wx,Cartan.s,Cartan.path,Complex.real_smul]]
    exact spin_diff _
  have vol (v w : ℂ) : wedge (Real.exp (u 0) • v) (Real.exp (u 0) • w) =
      Real.exp (u 0)^2 * wedge v w := by
    simp only [wedge,Complex.smul_re,Complex.smul_im,smul_eq_mul]; ring
  have reg := Cartan.regular h e sm
  have a0 : conn (Cartan.A q) (Cartan.B q) (Cartan.A q) =ᶠ[𝓝 0] wx := reg.mono fun _ t => t.1
  have b0 : conn (Cartan.A q) (Cartan.B q) (Cartan.B q) =ᶠ[𝓝 0] wy := reg.mono fun _ t => t.2
  rw [curvature,Cartan.along y,Cartan.along x,scaled,scaled,vol,curvature,
      Cartan.along a0,Cartan.along b0]
  rw [show ∀ (f g : ℂ → ℝ) v, (f+g) ∘ Cartan.path 0 v =
      (fun t => (f ∘ Cartan.path 0 v) t + (g ∘ Cartan.path 0 v) t) from fun _ _ _ => rfl]
  rw [show ∀ (f g : ℂ → ℝ) v, (f+g) ∘ Cartan.path 0 v =
      (fun t => (f ∘ Cartan.path 0 v) t + (g ∘ Cartan.path 0 v) t) from fun _ _ _ => rfl]
  rw [deriv_add dy (d_spin hb 1 p r).differentiableAt,
    deriv_add dx (d_spin ha Complex.I p r).differentiableAt,add_sub_add_comm,
    trace_eq d ha hb nz tor]
  field_simp
  ring

#print axioms scaled_curvature
end Conformal
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
