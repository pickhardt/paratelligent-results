import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! # Wirtinger calculus for the lowering operator

Use real Fréchet derivatives on complex-valued coefficients. The
parameter is i for the antiholomorphic derivative and -i for the
holomorphic derivative. -/
namespace Bolza.Poincare
open Complex
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

def D (k : ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  (fderiv ℝ f z 1 + k * fderiv ℝ f z I) * (1/2)

variable {f g : ℂ → ℂ} {z : ℂ} (k : ℂ)

theorem D_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D k (fun w => f w - g w) z = D k f z - D k g z := by
  simp only [D,fderiv_sub hf hg,ContinuousLinearMap.sub_apply]
  ring

theorem D_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D k (fun w => f w * g w) z = f z * D k g z + g z * D k f z := by
  simp only [D,fderiv_mul hf hg,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem D_const (c : ℂ) : D k (fun _ => c) z = 0 := by
  simp [D,fderiv_const]

private theorem diff2 (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl

private theorem dir (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z :=
  (diff2 hf).clm_apply (differentiableAt_const v)

theorem D_diff (hf : ContDiffAt ℝ 2 f z) : DifferentiableAt ℝ (D k f) z :=
  ((dir hf 1).add ((dir hf I).const_mul k)).mul_const _

private theorem dir_dir (hf : ContDiffAt ℝ 2 f z) (u v : ℂ) :
    fderiv ℝ (fun w => fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
  rw [fderiv_clm_apply (diff2 hf) (differentiableAt_const v)]
  simp [fderiv_const]

private theorem dir_D (hf : ContDiffAt ℝ 2 f z) (u : ℂ) :
    fderiv ℝ (D k f) z u =
      (fderiv ℝ (fderiv ℝ f) z u 1 + k * fderiv ℝ (fderiv ℝ f) z u I) * (1/2) := by
  unfold D
  rw [fderiv_mul_const ((dir hf 1).add ((dir hf I).const_mul k)),
    fderiv_add (dir hf 1) ((dir hf I).const_mul k),fderiv_const_mul (dir hf I)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,dir_dir hf]
  ring

theorem D_commute (l : ℂ) (hf : ContDiffAt ℝ 2 f z) :
    D k (D l f) z = D l (D k f) z := by
  have e := hf.isSymmSndFDerivAt (by simp) 1 I
  change (fderiv ℝ (D l f) z 1 + k * fderiv ℝ (D l f) z I) * (1/2) =
    (fderiv ℝ (D k f) z 1 + l * fderiv ℝ (D k f) z I) * (1/2)
  simp only [dir_D _ hf,e]
  ring

theorem D_id : D k (fun w => w) z = (1 + k * I) * (1/2) := by
  simp only [D,fderiv_id',ContinuousLinearMap.id_apply]

theorem D_conj : D k (fun w => conj w) z = (1 + k * (-I)) * (1/2) := by
  change D k conjCLE z = _
  unfold D
  rw [conjCLE.fderiv]
  change (conj 1 + k * conj I) * (1/2) = _
  rw [map_one,conj_I]

#print axioms D_commute
end
end Bolza.Poincare
