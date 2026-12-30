import JAdj
import JLocalScalar
import NineteenMeasure

/-! # Green's symmetry on smooth complex scalars

Conjugating the scalar Laplacian interchanges two Wirtinger derivatives.
Since they commute, the complex bilinear Dirichlet pairing is symmetric.
The same adjoint formula annihilates holomorphic one-forms.
-/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology Quasi.Surface
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

private theorem D_bar {F : ℂ → ℂ} {z : ℂ} (k : ℂ) (h : DifferentiableAt ℝ F z) :
    conj (D k F z) = D (conj k) (conjCLE ∘ F) z := by
  unfold D
  rw [fderiv_comp z conjCLE.differentiableAt h,conjCLE.fderiv]
  simp [map_add,map_mul,map_ofNat]

private theorem mixed_bar {F : ℂ → ℂ} (h : ContDiffAt ℝ 2 F 0) :
    conj (D I (D (-I) F) 0) = D I (D (-I) (conjCLE ∘ F)) 0 := by
  have e : conjCLE ∘ D (-I) F =ᶠ[𝓝 0] D I (conjCLE ∘ F) := by
    filter_upwards [h.eventually (by norm_num)] with w hw
    change conj (D (-I) F w) = _
    rw [D_bar _ (hw.differentiableAt (by norm_num)),map_neg,conj_I,neg_neg]
  rw [D_bar _ (D_diff _ h),conj_I,D_at _ e,
    D_commute (-I) I (conjCLE.contDiff.contDiffAt.comp 0 h)]

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {f g : X → ℂ}

theorem Reg.lower_raise (hf : Reg c 2 0 f) (x : X) :
    L c 1 (R c 0 f) x = -D I (D (-I) (f ∘ p x)) 0 := by
  have h₁ : Reg c 1 0 f := fun y => (hf y).of_le (by norm_num)
  rw [L,D_at I (h₁.raise_chart x),zero]
  have t : raiseLocal 0 (f ∘ p x) = D (-I) (f ∘ p x) := by
    funext z
    simp [raiseLocal]
  rw [t]

theorem Reg.conjugate (hf : Reg c 2 0 f) : Reg c 2 0 (conjCLE ∘ f) := by
  intro x
  rw [zero]
  have h := hf x
  rw [zero] at h
  exact conjCLE.contDiff.contDiffAt.comp 0 h

theorem Reg.lap_star (hf : Reg c 2 0 f) (x : X) :
    L c 1 (R c 0 (conjCLE ∘ f)) x = conj (L c 1 (R c 0 f) x) := by
  have h := hf x
  rw [zero] at h
  rw [hf.conjugate.lower_raise,hf.lower_raise,map_neg,mixed_bar h]
  rfl

variable [MeasurableSpace X] [T2Space X] [BorelSpace X] [CompactSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (charts : ∀ x, Disk.Chart ν (p x))
include meas charts

theorem area_adj (hf : Reg c 1 0 f) (hg : Reg c 1 1 g) :
    Moment.dot (area ν) (R c 0 f) g = Moment.dot (area ν) f (L c 1 g) := by
  have h := adj meas charts hf hg
  unfold Moment.dot at h
  unfold Moment.dot area
  rw [integral_smul_measure,integral_smul_measure,h]

theorem monic_zero (hf : Reg c 1 0 f) (hg : Reg c 1 1 g) (zeroL : L c 1 g = 0) :
    Moment.dot (area ν) (R c 0 f) g = 0 := by
  rw [area_adj meas charts hf hg,zeroL]
  simp [Moment.dot]

omit meas charts [TopologicalSpace X] [T2Space X] [BorelSpace X] [CompactSpace X] in
private theorem dot_swap (μ : Measure X) (u v : X → ℂ) :
    Moment.dot μ u v = conj (Moment.dot μ v u) := by
  simp only [Moment.dot,← integral_conj,Complex.star_def,map_mul,conj_conj,mul_comm]

theorem scalar_symmetry (hf : Reg c 2 0 f) (hg : Reg c 2 0 g) :
    Moment.dot (area ν) (R c 0 f) (R c 0 (conjCLE ∘ g)) =
    Moment.dot (area ν) (R c 0 g) (R c 0 (conjCLE ∘ f)) := by
  have h₁ : Reg c 1 0 f := fun y => (hf y).of_le (by norm_num)
  have h₂ : Reg c 1 0 (conjCLE ∘ f) := fun y => (hf.conjugate y).of_le (by norm_num)
  have r : Reg c 1 1 (R c 0 g) := Reg.up (k:=1) (by simpa using hg)
  have t : Reg c 1 1 (R c 0 (conjCLE ∘ g)) := Reg.up (k:=1) (by simpa using hg.conjugate)
  rw [area_adj meas charts h₁ t,dot_swap _ (R c 0 g),area_adj meas charts h₂ r,
    dot_swap _ _ (L c 1 (R c 0 g)),conj_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [hg.lap_star,Complex.star_def,conj_conj,Function.comp_apply,conjCLE_apply,mul_comm]

#print axioms scalar_symmetry
#print axioms monic_zero
end
end Bolza.Crossing.DiskOps
