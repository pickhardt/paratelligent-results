import HTForm
import HSNeumann

/-! # One Dirichlet form for the three spectral tests

Each test uses the same mean-zero inequality on the same domain.
The cylinder supplies an energy identity by unfolding a lifted profile
against its average. The gap estimate then follows by centering. -/
namespace Klein.Sys
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000
variable {X : Type} {lam ell : ℝ} {W : Primitive.Weak lam X}

structure Normal (A : Spline.Area W) (ell : ℝ) where
  c : Cover X
  lengthPos : 0 < ell
  finite : ∃ B : ℝ, ∀ x, c.count x ≤ B
  project : ∀ f : ℝ → ℝ, Continuous f →
    Integrable (c.push f) A.μ ∧
    (∫ x, c.push f x ∂A.μ) = 2 * ell * (∫ r in (0:ℝ)..R, f r * cosh r)
  unfoldEnergy : ∀ u g : ℝ → ℝ, Continuous u → Continuous g →
    (∀ r ∈ Icc (0:ℝ) R, HasDerivAt u (g r) r) → u R = 0 → g 0 = 0 → g R = 0 →
    W.domain (c.push u) ∧ Integrable (fun x => (c.push u x)^2) A.μ ∧
    ∃ avg slope : ℝ → ℝ, Continuous avg ∧ Continuous slope ∧
      (∀ r ∈ Icc (0:ℝ) R, HasDerivAt avg (slope r) r) ∧
      (∀ f : ℝ → ℝ, Continuous f →
        (∫ x, c.push u x * c.push f x ∂A.μ) =
          2 * ell * (∫ r in (0:ℝ)..R, avg r * (f r * cosh r))) ∧
      W.energy (c.push u) = 2 * ell * (∫ r in (0:ℝ)..R, g r * cosh r * slope r)

def Normal.cylinder {A : Spline.Area W} (d : Normal A ell) {η : ℝ} (he : η = lam) :
    @Cylinder X A.measurable η ell := by
    letI := A.measurable
    refine ⟨A.μ,d.c,d.lengthPos,d.finite,d.project,?_⟩
    intro u g cu cg diff e f h
    obtain ⟨wd,si,m,n,cm,cn,der,pr,eq⟩ := d.unfoldEnergy u g cu cg diff e f h
    refine ⟨m,n,cm,cn,der,pr,?_⟩
    dsimp only
    rw [← eq,he]
    exact ⟨A.positive _ wd,A.rayleigh _ wd (d.project u cu).1 si⟩

#print axioms Normal.cylinder
end
end Klein.Sys
