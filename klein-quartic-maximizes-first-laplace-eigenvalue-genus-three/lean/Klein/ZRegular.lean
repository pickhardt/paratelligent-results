import ZCurl

/-! # The conformal curvature formula in a Codazzi coframe -/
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

theorem coframe_diff (d : DifferentiableAt ℂ q z) (l : ‖z‖ < 1) :
    DifferentiableAt ℝ (Cartan.A q) z ∧ DifferentiableAt ℝ (Cartan.B q) z := by
  have t : DifferentiableAt ℝ Cartan.s z := by
    exact ((differentiableAt_const (1:ℝ)).sub
      ((Complex.reCLM.differentiableAt (x:=z)).pow 2)).sub
        ((Complex.imCLM.differentiableAt (x:=z)).pow 2)
  have sc : DifferentiableAt ℝ (Complex.ofRealCLM ∘ Cartan.s) z :=
    Complex.ofRealCLM.differentiableAt.comp z t
  have nz : (Complex.ofRealCLM ∘ Cartan.s) z ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Cartan.pos l).ne'
  have b : DifferentiableAt ℝ (fun t => 2 / (Cartan.s t : ℂ)) z := by
    simpa only [div_eq_mul_inv,Function.comp_def,Complex.ofRealCLM_apply] using (sc.inv nz).const_mul (2:ℂ)
  have c := (sc.const_mul (2:ℂ)).mul
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z (d.restrictScalars ℝ))
  exact ⟨b.add c,(b.sub c).const_mul Complex.I⟩

theorem center_data (h : DifferentiableOn ℂ q (ball 0 1))
    (e : q 0 = conj m) (sm : ‖m‖ < 1) :
    DifferentiableAt ℝ (Cartan.A q) 0 ∧ DifferentiableAt ℝ (Cartan.B q) 0 ∧
    wedge (Cartan.A q 0) (Cartan.B q 0) ≠ 0 ∧ fderiv ℝ (Cartan.B q) 0 1 = fderiv ℝ (Cartan.A q) 0 Complex.I := by
  have d := h.differentiableAt (ball_mem_nhds 0 zero_lt_one)
  obtain ⟨r,t⟩ := coframe_diff d (by simp)
  refine ⟨r,t,?_,?_⟩
  · rw [Cartan.center e]
    nlinarith [norm_nonneg m]
  have E := Cartan.torsion d (by simp)
  rw [Cartan.exterior,(on_line t 1).deriv,(on_line r Complex.I).deriv] at E
  simp only [wx,wy,Complex.zero_im,Complex.zero_re,mul_zero,zero_div,Complex.ofReal_zero,
    zero_mul,sub_zero] at E
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left Complex.I_ne_zero)

theorem conn_local (h : DifferentiableOn ℂ q (ball 0 1)) (e : q 0 = conj m)
    (sm : ‖m‖ < 1) (d : ContDiffAt ℝ 2 u 0) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      conn (scaled u (Cartan.A q)) (scaled u (Cartan.B q)) (scaled u (Cartan.A q)) z =
        wx z + spinTerm u (Cartan.A q) (Cartan.B q) (Cartan.A q) z ∧
      conn (scaled u (Cartan.A q)) (scaled u (Cartan.B q)) (scaled u (Cartan.B q)) z =
        wy z + spinTerm u (Cartan.A q) (Cartan.B q) (Cartan.B q) z := by
  obtain ⟨ca,cb,nz,_⟩ := center_data h e sm
  filter_upwards [Cartan.regular h e sm,ball_mem_nhds (0:ℂ) zero_lt_one,
    (wedge_diff ca cb).continuousAt.eventually_ne nz,d.eventually (by simp)] with z v l i k
  obtain ⟨da,db⟩ := coframe_diff (h.differentiableAt (isOpen_ball.mem_nhds l))
    (mem_ball_zero_iff.mp l)
  rw [spin_law (k.differentiableAt (by norm_num)) da db i, v.1,
      spin_law (k.differentiableAt (by norm_num)) da db i, v.2]
  exact ⟨rfl,rfl⟩

#print axioms conn_local
end Conformal
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
