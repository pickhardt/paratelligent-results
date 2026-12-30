import ZSpectral
import WQuartic

/-! # Weak eigenbases on measured scalar test spaces

Scalar values live on the original surface while gradient components may
live in chamber frames on the cut. Neither measure needs full support. All changes of representatives are made almost everywhere.
Neither the normalization of the first mode nor a gradient Gram matrix is
part of the input. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000

structure WeakBasis {S U : Type} [MeasurableSpace S] [MeasurableSpace U] (μ : Measure S) (ν : Measure U)
    (test : (S → ℝ) → Prop) (grad : (S → ℝ) → U → ℂ) (p : ℝ) where
  basis : HilbertBasis ℕ ℝ (RealL2 μ)
  levels : ℕ → ℝ
  positive : 0 < p
  order : ∀ i, i ≠ 0 → p ≤ levels i
  rep : ℕ → S → ℝ
  reads : ∀ i, basis i =ᵐ[μ] rep i
  smooth : ∀ i, test (rep i)
  member : ∀ f, test f → MemLp f 2 μ ∧ MemLp (grad f) 2 ν
  weak : ∀ i f, test f → (∫ x, ⟪grad (rep i) x,grad f x⟫ ∂ν) =
    levels i * (∫ x, rep i x * f x ∂μ)

namespace WeakBasis
variable {S U : Type} [MeasurableSpace S] [MeasurableSpace U] {μ : Measure S} {ν : Measure U}
    {test : (S → ℝ) → Prop} {grad : (S → ℝ) → U → ℂ} {p : ℝ}
    (b : WeakBasis μ ν test grad p)

def modeGrad (i : ℕ) : Lp ℂ 2 ν := (b.member _ (b.smooth i)).2.toLp _

theorem modeGrad_ae (i : ℕ) : b.modeGrad i =ᵐ[ν] grad (b.rep i) :=
  (b.member _ (b.smooth i)).2.coeFn_toLp

theorem test_eq {f : S → ℝ} (h : test f) (u : RealL2 μ) (v : Lp ℂ 2 ν)
    (hu : u =ᵐ[μ] f) (hv : v =ᵐ[ν] grad f) (i : ℕ) :
    ⟪b.modeGrad i,v⟫ = b.levels i * ⟪b.basis i,u⟫ := by
  rw [L2.inner_def,innerL2]
  refine Eq.trans (integral_congr_ae ?_) ((b.weak i f h).trans ?_)
  · filter_upwards [b.modeGrad_ae i,hv] with x hx ex
    rw [hx,ex]
  · refine congrArg (fun r => b.levels i * r) (integral_congr_ae ?_)
    filter_upwards [b.reads i,hu] with x hx ex
    rw [hx,ex]

theorem gram (i j : ℕ) :
    ⟪b.modeGrad i,b.modeGrad j⟫ = if i = j then b.levels i else 0 :=
  modal_gram b.basis b.modeGrad b.levels
    (fun n k => b.test_eq (b.smooth k) _ _ (b.reads k) (b.modeGrad_ae k) n) i j

theorem mean_mode (one : test (fun _ => 1)) (one_zero : ∀ x, grad (fun _ => 1) x = 0)
    {f : S → ℝ} {u : RealL2 μ} (hu : u =ᵐ[μ] f)
    (mean : ∫ x, f x ∂μ = 0) (pos : 0 < ∫ x, f x ^ 2 ∂μ) : ⟪b.basis 0,u⟫ = 0 := by
  let c := (b.member _ one).1.toLp _
  have hc : c =ᵐ[μ] fun _ => (1:ℝ) := (b.member _ one).1.coeFn_toLp
  have nz : c ≠ 0 := by
    intro h
    rw [h] at hc
    refine pos.ne' ((integral_congr_ae (f:=fun x => f x ^ 2) (g:=fun _ => (0:ℝ)) ?_).trans
      (integral_zero _ _))
    filter_upwards [hc,Lp.coeFn_zero ℝ 2 μ] with x hx ex
    rw [ex,Pi.zero_apply] at hx
    exact (zero_ne_one hx).elim
  refine constant_test b.basis b.levels p b.positive b.order c u nz ?_ ?_
  · intro i
    have c0 : (0 : Lp ℂ 2 ν) =ᵐ[ν] grad (fun _ => 1) := by
      filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
      rw [hx,Pi.zero_apply,one_zero]
    rw [← b.test_eq one c 0 hc c0 i,inner_zero_right]
  · rw [innerL2]
    refine Eq.trans (integral_congr_ae ?_) mean
    filter_upwards [hc,hu] with x hx ex
    rw [hx,ex,one_mul]

include b in
theorem poincare (one : test (fun _ => 1)) (one_zero : ∀ x, grad (fun _ => 1) x = 0)
    {f : S → ℝ} (hf : test f) (mean : ∫ x, f x ∂μ = 0) (pos : 0 < ∫ x, f x ^ 2 ∂μ) :
    p * (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, ‖grad f x‖ ^ 2 ∂ν := by
  let u := (b.member _ hf).1.toLp f
  let v := (b.member _ hf).2.toLp (grad f)
  have hu : u =ᵐ[μ] f := (b.member _ hf).1.coeFn_toLp
  have hv : v =ᵐ[ν] grad f := (b.member _ hf).2.coeFn_toLp
  have m : (∫ x, f x ^ 2 ∂μ) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq,innerL2]
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx
    rw [hx,sq]
  have e : (∫ x, ‖grad f x‖ ^ 2 ∂ν) = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [hx,real_inner_self_eq_norm_sq]
  rw [m,e]
  exact spectral_gap b.basis b.modeGrad b.levels p b.positive b.order b.gram u v
    (b.mean_mode one one_zero hu mean pos) (b.test_eq hf u v hu hv)

#print axioms gram
#print axioms mean_mode
#print axioms poincare
end WeakBasis
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
