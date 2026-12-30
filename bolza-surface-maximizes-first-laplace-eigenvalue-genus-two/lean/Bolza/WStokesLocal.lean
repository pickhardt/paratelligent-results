import WBochnerTests

/-! # Product rules for the two Green formulas

Pairing neighboring weights gives a differential of weight one.
The inverse metric is required for the pairing of weights two and one.
At the center of a Poincaré chart the connection correction vanishes. -/
namespace Bolza.Poincare
open Complex Lowering
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def flux1 (f g : ℂ → ℂ) (z : ℂ) := f z * conj (g z)
def flux2 (f g : ℂ → ℂ) (z : ℂ) := metricInv z * flux1 f g z

variable {f g : ℂ → ℂ}

private theorem D_star (hg : DifferentiableAt ℝ g 0) :
    D I (fun z => conj (g z)) 0 = conj (D (-I) g 0) := by
  change D I (conjCLE ∘ g) 0 = _
  unfold D
  rw [fderiv_comp _ conjCLE.differentiableAt hg,conjCLE.fderiv]
  change (conj (fderiv ℝ g 0 1) + I * conj (fderiv ℝ g 0 I)) * (1/2) = _
  simp [map_ofNat]

private theorem D_flux (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    D I (flux1 f g) 0 = f 0 * conj (D (-I) g 0) + conj (g 0) * D I f 0 := by
  have e : DifferentiableAt ℝ (fun z => conj (g z)) 0 := conjCLE.differentiableAt.comp 0 hg
  unfold flux1
  rw [D_mul I hf e,D_star hg]

private theorem D_metric : D I metricInv 0 = 0 := by
  have h : DifferentiableAt ℝ gap 0 :=
    (differentiableAt_id'.mul (show DifferentiableAt ℝ (fun z : ℂ => conj z) 0 from
      conjCLE.differentiableAt)).const_sub _
  unfold metricInv
  rw [D_mul I (h.mul h) (differentiableAt_const _),D_mul I h h,D_const,gapBar]
  ring

private theorem D_flux2 (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    D I (flux2 f g) 0 = metricInv 0 * D I (flux1 f g) 0 := by
  have h : DifferentiableAt ℝ gap 0 :=
    (differentiableAt_id'.mul (show DifferentiableAt ℝ (fun z : ℂ => conj z) 0 from
      conjCLE.differentiableAt)).const_sub _
  have hm : DifferentiableAt ℝ metricInv 0 := (h.mul h).mul_const _
  have he : DifferentiableAt ℝ (flux1 f g) 0 := hf.mul (conjCLE.differentiableAt.comp 0 hg)
  unfold flux2
  rw [D_mul I hm he,D_metric,mul_zero,add_zero]

private theorem re_inner (a b : ℂ) : ⟪a,b⟫_ℝ = (a * conj b).re := by
  rw [real_inner_comm,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  rfl

private theorem both_star (a b : ℂ) : ⟪star a,star b⟫_ℝ = ⟪a,b⟫_ℝ := by
  rw [real_inner_comm b a,re_inner,re_inner,Complex.star_def,
    starRingEnd_self_apply,mul_comm]

theorem flux1_identity (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    (lower (flux1 f g) 0).re =
      ⟪lower f 0,g 0⟫_ℝ - ⟪f 0 / 2,adj1 g 0 / 2⟫_ℝ := by
  rw [re_inner,re_inner,← sub_re]
  apply congrArg Complex.re
  unfold lower
  rw [D_flux hf hg]
  simp [map_ofNat,adj1,metricInv,gap]
  ring

theorem flux2_identity (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) :
    (lower (flux2 f g) 0).re =
      ⟪lower f 0 / 2,g 0 / 2⟫_ℝ - ⟪star (f 0 / 4),raised g⟫_ℝ := by
  rw [raised,both_star,re_inner,re_inner,← sub_re]
  apply congrArg Complex.re
  unfold lower
  rw [D_flux2 hf hg,D_flux hf hg]
  simp [map_ofNat,adj2,metricInv,connection,gap]
  ring

#print axioms flux1_identity
#print axioms flux2_identity
end
end Bolza.Poincare
