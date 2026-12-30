import XPullback

/-! # The Hessian under a change of coordinates

The first term of the chain rule transports the Hessian. The second
term vanishes in the trace when the coordinate change is conformal
or anticonformal. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {x : E}

private theorem d2 (h : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (show ContDiffAt ℝ 1 (fderiv ℝ f) x from h.fderiv_right (by norm_num)).differentiableAt le_rfl

theorem second_axis (h : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fun z => fderiv ℝ f z v) x u = secondAt f x u v :=
  congrArg (fun L : E →L[ℝ] F => L u)
    (((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x (d2 h).hasFDerivAt).fderiv)

theorem second_congr {k : E → F} (e : f =ᶠ[𝓝 x] k) (u v : E) :
    secondAt f x u v = secondAt k x u v := by
  have a : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ k := e.fderiv
  rw [secondAt,secondAt,a.fderiv_eq]

theorem second_comp {l : F → G} (b : ContDiffAt ℝ 2 l (f x)) (a : ContDiffAt ℝ 2 f x)
    (u v : E) :
    secondAt (l ∘ f) x u v =
      fderiv ℝ l (f x) (secondAt f x u v) +
        secondAt l (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  have df := a.differentiableAt (by norm_num)
  have k := ((d2 b).hasFDerivAt.comp x df.hasFDerivAt).clm_apply
    ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x (d2 a).hasFDerivAt)
  have e : (fun z => fderiv ℝ (l ∘ f) z v) =ᶠ[𝓝 x]
      (fun z => fderiv ℝ l (f z) (fderiv ℝ f z v)) := by
    filter_upwards [a.eventually (by simp),df.continuousAt.eventually (b.eventually (by simp))]
      with y ah bh
    rw [fderiv_comp y (bh.differentiableAt (by norm_num)) (ah.differentiableAt (by norm_num))]
    rfl
  rw [← second_axis (b.comp _ a),e.fderiv_eq]
  exact congrArg (fun L : E →L[ℝ] G => L u) k.fderiv

theorem second_component (l : F →L[ℝ] G) (a : ContDiffAt ℝ 2 f x) (u v : E) :
    secondAt (l ∘ f) x u v = l (secondAt f x u v) := by
  rw [second_comp l.contDiff.contDiffAt a]
  have e : fderiv ℝ ⇑l = fun _ => l := funext (fun _ => l.hasFDerivAt.fderiv)
  simp [secondAt,e]

end

theorem trace_zero {φ : StripPoint → ℂ} {x : StripPoint} (d : ContDiffAt ℝ 2 φ x)
    {ζ : ℂ} (h : ζ = Complex.I ∨ ζ = -Complex.I)
    (cr : ∀ᶠ t in 𝓝 x, fderiv ℝ φ t sy = ζ * fderiv ℝ φ t sx) :
    traceAtPoint φ x = 0 := by
  have k (v : StripPoint) : secondAt φ x v sy = ζ * secondAt φ x v sx := by
    let L := (ContinuousLinearMap.mul ℝ ℂ ζ)
    have a := (((ContinuousLinearMap.apply ℝ ℂ sx).hasFDerivAt.comp x (d2 d).hasFDerivAt))
    have e : (fun z => fderiv ℝ φ z sy) =ᶠ[𝓝 x] L ∘ (fun z => fderiv ℝ φ z sx) := cr
    rw [← second_axis d,e.fderiv_eq]
    exact congrArg (fun A : StripPoint →L[ℝ] ℂ => A v) (L.hasFDerivAt.comp x a).fderiv
  rw [traceAtPoint,k sy,second_symm d sy sx,k sx,←mul_assoc]
  rcases h with rfl|rfl <;> simp

#print axioms second_comp
#print axioms second_component
#print axioms trace_zero
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
