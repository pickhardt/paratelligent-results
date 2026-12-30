import NineteenLocalBase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The product rule for the positive Laplacian in a centered chart

Use an orthonormal conformal coordinate at the point in question.
The metric factor at its center is one. In real dimension two the
positive Laplacian there is the negative Euclidean trace. -/
namespace Bolza.Quasi.Lens
open scoped InnerProductSpace
open Filter Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def dir (v : ℂ) (f : ℂ → ℝ) (x : ℂ) : ℝ := fderiv ℝ f x v

def chartJet (f : ℂ → ℝ) : Jet :=
  ⟨f 0, ⟨dir 1 f 0, dir Complex.I f 0⟩, -(dir 1 (dir 1 f) 0 + dir Complex.I (dir Complex.I f) 0)⟩

def AtJet (f : ℂ → ℝ) (j : Jet) : Prop := ContDiffAt ℝ 2 f 0 ∧ chartJet f = j

variable {f h : ℂ → ℝ} {x : ℂ}

theorem AtJet.ofSmooth (hf : ContDiffAt ℝ 2 f 0) : AtJet f (chartJet f) :=
  ⟨hf,rfl⟩

theorem dir_add (u : ℂ) (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ h x) :
    dir u (fun z => f z + h z) x = dir u f x + dir u h x := by
  rw [dir, fderiv_add a b]
  rfl

theorem dir_mul (u : ℂ) (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ h x) :
    dir u (fun z => f z * h z) x = f x * dir u h x + h x * dir u f x := by
  rw [dir, fderiv_mul a b]
  rfl

theorem dir_congr (u : ℂ) (e : f =ᶠ[𝓝 x] h) : dir u f =ᶠ[𝓝 x] dir u h := by
  filter_upwards [e.fderiv (𝕜:=ℝ)] with y hy
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) hy

theorem dir_diff (u : ℂ) (a : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (dir u f) x := by
  have t : ContDiffAt ℝ 1 (fderiv ℝ f) x := a.fderiv_right (by norm_num)
  exact (t.clm_apply (contDiffAt_const (c:=u))).differentiableAt le_rfl

theorem dir₂_add (u : ℂ) (a : ContDiffAt ℝ 2 f x) (b : ContDiffAt ℝ 2 h x) :
    dir u (dir u (fun z => f z + h z)) x = dir u (dir u f) x + dir u (dir u h) x := by
  have k : dir u (fun z => f z + h z) =ᶠ[𝓝 x] fun z => dir u f z + dir u h z := by
    filter_upwards [a.eventually (by norm_num), b.eventually (by norm_num)] with y ay by'
    exact dir_add u (ay.differentiableAt (by norm_num)) (by'.differentiableAt (by norm_num))
  exact (dir_congr u k).eq_of_nhds.trans (dir_add u (dir_diff u a) (dir_diff u b))

theorem dir₂_mul (u : ℂ) (a : ContDiffAt ℝ 2 f x) (b : ContDiffAt ℝ 2 h x) :
    dir u (dir u (fun z => f z * h z)) x =
    f x * dir u (dir u h) x + h x * dir u (dir u f) x + 2 * dir u f x * dir u h x := by
  have k : dir u (fun z => f z * h z) =ᶠ[𝓝 x] fun z => f z * dir u h z + h z * dir u f z := by
    filter_upwards [a.eventually (by norm_num), b.eventually (by norm_num)] with y ay by'
    exact dir_mul u (ay.differentiableAt (by norm_num)) (by'.differentiableAt (by norm_num))
  have da := a.differentiableAt (by norm_num)
  have db := b.differentiableAt (by norm_num)
  rw [(dir_congr u k).eq_of_nhds,dir_add u (da.mul (dir_diff u b)) (db.mul (dir_diff u a)),
    dir_mul u da (dir_diff u b),dir_mul u db (dir_diff u a)]
  ring

theorem chartJet_add (a : ContDiffAt ℝ 2 f 0) (b : ContDiffAt ℝ 2 h 0) :
    chartJet (fun z => f z + h z) = (chartJet f).add (chartJet h) := by
  unfold chartJet Jet.add
  simp only [dir₂_add _ a b,dir_add _ (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num)),
    Jet.mk.injEq, true_and]
  constructor
  · rfl
  · ring

theorem chartJet_mul (a : ContDiffAt ℝ 2 f 0) (b : ContDiffAt ℝ 2 h 0) :
    chartJet (fun z => f z * h z) = (chartJet f).mul (chartJet h) := by
  unfold chartJet Jet.mul
  simp only [dir₂_mul _ a b,dir_mul _ (a.differentiableAt (by norm_num)) (b.differentiableAt (by norm_num)),
    Jet.mk.injEq, true_and]
  constructor
  · apply Complex.ext <;> simp [Complex.real_smul]
  · rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    dsimp only
    ring

theorem chartJet_congr (e : f =ᶠ[𝓝 0] h) : chartJet f = chartJet h := by
  unfold chartJet
  rw [e.eq_of_nhds, (dir_congr 1 e).eq_of_nhds, (dir_congr Complex.I e).eq_of_nhds,
    (dir_congr 1 (dir_congr 1 e)).eq_of_nhds, (dir_congr Complex.I (dir_congr Complex.I e)).eq_of_nhds]

theorem chartRules : Evaluator AtJet where
  add := by
    rintro f h j k ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a.add b, chartJet_add a b⟩
  mul := by
    rintro f h j k ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a.mul b, chartJet_mul a b⟩
  unique := fun a b => a.2.symm.trans b.2
  value := fun a => congrArg Jet.v a.2
  congr := fun e a => ⟨a.1.congr_of_eventuallyEq e.symm,(chartJet_congr e).symm.trans a.2⟩

#print axioms chartRules
end
end Bolza.Quasi.Lens
