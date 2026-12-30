import HTForm

/-! # Three-tube estimate without any external quadrature data

The unfolding laws apply to arbitrary panel functions, and Green's
formula to arbitrary even, compactly supported piecewise C² profiles
with matching first derivatives. All three use the cut-surface form. -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 23000
variable {X : Type} {lam a b c : ℝ} {W : Primitive.Weak lam X}

structure Cover (A : Area W) (a b c : ℝ) where
  s : Sheets X
  unfoldOne : ∀ f, regular f → Integrable (s.push f) A.μ ∧
    (∫ x, s.push f x ∂A.μ) = one f*(a+b+c)
  unfoldTwo : ∀ f g, regular f → regular g → Integrable (s.off f g) A.μ ∧
    (∫ x, s.off f g x ∂A.μ) = 2*pair (plane f g) (a/2) (b/2) (c/2)
  green : ∀ f d u, Smooth f d u →
    W.domain (s.push f) ∧ Integrable (fun x => (s.push f x)^2) A.μ ∧
    Integrable (fun x => s.push f x*s.push (radial f d u) x) A.μ ∧
    (∫ x, s.push f x*s.push (radial f d u) x ∂A.μ) =
      (∫ x, (s.push f x)^2 ∂A.μ) - W.energy (s.push f)/G

variable {A : Area W} (z : Cover A a b c)
include z

theorem Cover.spectral (gap : G ≤ lam) :
    diagTerm*(a+b+c) + 2*pair J (a/2) (b/2) (c/2) ≤ mass^2/(8*π)*(a+b+c)^2 := by
  letI := A.measurable
  have p : regular profile := by intro i _;unfold profile Quad.ev;fun_prop
  have q : regular response := by intro i _;unfold response Quad.ev;fun_prop
  obtain ⟨hf,em⟩ := z.unfoldOne profile p
  obtain ⟨hd,ed⟩ := z.unfoldOne (product profile response) (fun i hi => (p i hi).mul (q i hi))
  obtain ⟨ho,eo⟩ := z.unfoldTwo profile response p q
  obtain ⟨dom,sq,hw,ew⟩ := z.green _ _ _ smooth
  rw [ident] at hw ew
  rw [plane_eq] at eo
  change (∫ x, z.s.push profile x ∂A.μ) = mass*(a+b+c) at em
  change (∫ x, z.s.push (product profile response) x ∂A.μ) = diagTerm*(a+b+c) at ed
  have h := integral_mono (hd.add'' ho) hw z.s.discard
  rw [integral_add hd ho,ed,eo,ew] at h
  have v := A.rayleigh (z.s.push profile) dom hf sq
  have h₀ : 0 < G := by norm_num [G]
  have u := (div_le_div_of_nonneg_left (A.positive _ dom) h₀ gap)
  rw [em,mul_pow] at v
  rw [mul_comm lam,← le_div_iff₀ (h₀.trans_le gap)] at v
  rw [div_mul_eq_mul_div]
  linarith only [h,u,v]

theorem Cover.lower (gap : G ≤ lam) (ha : a/2 ∈ box) (hb : b/2 ∈ box) (hc : c/2 ∈ box) :
    12.27 < a+b+c := by
  by_contra! hu
  have lo : 3*3.9264 ≤ a+b+c := by linarith only [ha.1,hb.1,hc.1]
  have h := estimate ha hb hc
  rw [show (a/2+b/2+c/2)/3 = (a+b+c)/6 by ring] at h
  linarith only [z.spectral gap,h,obstruction lo hu]
#print axioms Cover.lower
end
end Klein.Spline
