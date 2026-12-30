import KChain

/-! # A common scalar term for two solutions of a linear ODE

If u' = v and v' = H u, form the function z conj(u) + (1 − |z|²) conj(v).
Its Beltrami defect is the function itself times a coefficient independent
of u and v. The common term will cancel upon taking a ratio. -/
namespace Bolza.Quasi.Surface.Curv.Riccati
open Poincare Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000

variable {u v H : ℂ → ℂ} {z : ℂ}

def row (u v : ℂ → ℂ) (z : ℂ) := z * conj (u z) + gap z * conj (v z)

theorem row_smooth (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    ContDiffAt ℝ 2 (row u v) 0 := by
  have a : ContDiffAt ℝ 2 (conjCLE ∘ u) 0 :=
    conjCLE.contDiff.contDiffAt.comp 0 (hu.contDiffAt.restrict_scalars ℝ)
  have b : ContDiffAt ℝ 2 (conjCLE ∘ v) 0 :=
    conjCLE.contDiff.contDiffAt.comp 0 (hv.contDiffAt.restrict_scalars ℝ)
  have g : ContDiffAt ℝ 2 gap 0 :=
    contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)
  exact (contDiffAt_id.mul a).add (g.mul b)

private theorem conj_hol (hu : DifferentiableAt ℂ u z) (k : ℂ) :
    D (conj k) (conjCLE ∘ u) z = conj (D k u z) := by
  unfold D
  rw [fderiv_comp z conjCLE.differentiableAt (hu.restrictScalars ℝ),conjCLE.fderiv]
  simp [map_add,map_mul,map_ofNat]

private theorem conj_diff (hu : DifferentiableAt ℂ u z) :
    DifferentiableAt ℝ (conjCLE ∘ u) z :=
  conjCLE.differentiableAt.comp z (hu.restrictScalars ℝ)

private theorem Drow (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z) (k : ℂ) :
    D k (row u v) z =
      z * D k (conjCLE ∘ u) z + conj (u z) * ((1 + k * I) * (1/2)) +
      (gap z * D k (conjCLE ∘ v) z + conj (v z) * D k gap z) := by
  have dg : DifferentiableAt ℝ gap z :=
    (differentiableAt_id'.mul conjCLE.differentiableAt).const_sub _
  have add (f g : ℂ → ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
      D k (fun w => f w + g w) z = D k f z + D k g z := by
    simp only [D,fderiv_add hf hg,ContinuousLinearMap.add_apply]
    ring
  change D k (fun w => w * (conjCLE ∘ u) w + gap w * (conjCLE ∘ v) w) z = _
  rw [add _ _ (differentiableAt_id'.mul (conj_diff hu)) (dg.mul (conj_diff hv)),
    D_mul k differentiableAt_id' (conj_diff hu),D_mul k dg (conj_diff hv),D_id]
  rfl

theorem row_z (hu : DifferentiableAt ℂ u z) (hv : DifferentiableAt ℂ v z) :
    D (-I) (row u v) z = conj (u z) - conj z * conj (v z) := by
  have vanish {f : ℂ → ℂ} (h : DifferentiableAt ℂ f z) :
      D (-I) (conjCLE ∘ f) z = 0 := by
    simpa only [conj_I,bar_hol h,map_zero] using conj_hol h I
  rw [Drow hu hv,vanish hu,vanish hv,gapHol,neg_mul,I_mul_I]
  ring

theorem row_equation (hu : HasDerivAt u (v z) z) (hv : HasDerivAt v (H z * u z) z) :
    D I (row u v) z = D (-I) (row u v) z * (gap z ^ 2 * conj (H z)) +
      (conj (H z) * gap z * conj z) * row u v z := by
  have diff {f : ℂ → ℂ} {d : ℂ} (h : HasDerivAt f d z) :
      D I (conjCLE ∘ f) z = conj d := by
    simpa only [map_neg,conj_I,neg_neg,hol_hol h.differentiableAt,h.deriv] using
      conj_hol h.differentiableAt (-I)
  rw [row_z hu.differentiableAt hv.differentiableAt,Drow hu.differentiableAt hv.differentiableAt,
    diff hu,diff hv,gapBar,map_mul,I_mul_I,row]
  unfold gap
  ring

#print axioms row_equation
end
end Bolza.Quasi.Surface.Curv.Riccati
