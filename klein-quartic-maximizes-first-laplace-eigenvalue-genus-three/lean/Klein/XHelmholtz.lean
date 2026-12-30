import XEquation

/-! # Conformal covariance of the scalar equation

A change of coordinates is allowed to reverse orientation. Its local
Cauchy–Riemann equations remove the first-order term in the chain rule,
and its scale converts the disk Laplacian into the collar potential. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

private theorem rotation (f : ℂ → ℂ) (z v : ℂ) :
    secondAt f z v v + secondAt f z (Complex.I * v) (Complex.I * v) =
      ((‖v‖^2 : ℝ) : ℂ) * (secondAt f z 1 1 + secondAt f z Complex.I Complex.I) := by
  have a : v = v.re • (1:ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have b : Complex.I * v = v.re • Complex.I - v.im • (1:ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have k : ‖v‖^2 = v.re^2 + v.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  let L := fderiv ℝ (fderiv ℝ f) z
  change L v v + L (Complex.I * v) (Complex.I * v) =
    ((‖v‖^2 : ℝ) : ℂ) * (L 1 1 + L Complex.I Complex.I)
  rw [k,b]
  conv_lhs => lhs; rw [a]
  simp only [map_add,map_sub,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply]
  simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_pow]
  ring

private theorem rotated (f : ℂ → ℂ) (z v : ℂ) {ζ : ℂ}
    (h : ζ = Complex.I ∨ ζ = -Complex.I) :
    secondAt f z v v + secondAt f z (ζ * v) (ζ * v) =
      ((‖v‖^2 : ℝ) : ℂ) * (secondAt f z 1 1 + secondAt f z Complex.I Complex.I) := by
  rw [← rotation]
  rcases h with rfl|rfl
  · rfl
  · simp [secondAt]

theorem trace_comp {f : ℂ → ℂ} {φ : StripPoint → ℂ} {x : StripPoint}
    (p : ContDiffAt ℝ 2 f (φ x)) (d : ContDiffAt ℝ 2 φ x)
    {ζ : ℂ} (h : ζ = Complex.I ∨ ζ = -Complex.I)
    (cr : fderiv ℝ φ x sy = ζ * fderiv ℝ φ x sx) (l : traceAtPoint φ x = 0) :
    traceAtPoint (f ∘ φ) x = ((‖fderiv ℝ φ x sx‖^2 : ℝ) : ℂ) *
      (secondAt f (φ x) 1 1 + secondAt f (φ x) Complex.I Complex.I) := by
  unfold traceAtPoint at *
  rw [second_comp p d,second_comp p d,add_add_add_comm,← map_add,l,map_zero,zero_add,cr]
  exact rotated _ _ _ h

theorem helmholtz_of_trace {P : Field} (e : ChartEquation g P) (t : ChartSmooth P)
    (a : Gallery.Collar g) (i : Atlas.Face) (j : Fin 8) {U φ : StripPoint → ℂ}
    {x : StripPoint} (d : ContDiffAt ℝ 2 φ x) (hz : φ x ∈ Hurwitz.sector)
    {ζ : ℂ} (h : ζ = Complex.I ∨ ζ = -Complex.I)
    (cr : fderiv ℝ φ x sy = ζ * fderiv ℝ φ x sx) (l : traceAtPoint φ x = 0)
    (norm : ‖fderiv ℝ φ x sx‖^2 = (a.density x.2)^2 * (factor (φ x))^2)
    (eq : ∀ᶠ t in 𝓝 x, U t = P i (φ t) j) :
    traceAtPoint U x = -a.potential x.2 * U x := by
  let f := fun z => P i z j
  let p := PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) j
  have c : ContDiffAt ℝ 2 f (φ x) := p.contDiff.contDiffAt.comp _ (t.at_point i hz.1)
  have m : U =ᶠ[𝓝 x] f ∘ φ := eq
  have w : traceAtPoint U x = traceAtPoint (f ∘ φ) x :=
    congrArg₂ (· + ·) (second_congr m sx sx) (second_congr m sy sy)
  rw [w,trace_comp c d h cr l,norm,m.self_of_nhds,Function.comp_apply,Gallery.Collar.potential,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  unfold f
  linear_combination - (a.density x.2 : ℂ)^2 * e.entry t i j hz

theorem helmholtz_at {P : Field} (e : ChartEquation g P) (t : ChartSmooth P)
    (a : Gallery.Collar g) (i : Atlas.Face) (j : Fin 8) {U φ : StripPoint → ℂ}
    {x : StripPoint} (d : ContDiffAt ℝ 2 φ x) (hz : φ x ∈ Hurwitz.sector)
    {ζ : ℂ} (h : ζ = Complex.I ∨ ζ = -Complex.I)
    (cr : ∀ᶠ t in 𝓝 x, fderiv ℝ φ t sy = ζ * fderiv ℝ φ t sx)
    (norm : ‖fderiv ℝ φ x sx‖^2 = (a.density x.2)^2 * (factor (φ x))^2)
    (eq : ∀ᶠ t in 𝓝 x, U t = P i (φ t) j) :
    traceAtPoint U x = -a.potential x.2 * U x :=
  helmholtz_of_trace e t a i j d hz h cr.self_of_nhds (trace_zero d h cr) norm eq

#print axioms helmholtz_at
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
