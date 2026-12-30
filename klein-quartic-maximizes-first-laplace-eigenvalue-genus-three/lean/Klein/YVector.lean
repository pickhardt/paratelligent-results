import YTest
import YEnergy

/-! # General analytic inputs for weak vector fields
These laws quantify over the entire vector space or all square
integrable tensors. They contain no condition on the shear or the curve.
The weak kernel statement asks for a regular representative in the atlas. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

open Gauge
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
abbrev VectorEnergy := Energy s.spectrum.cutBasis s.spectrum.scalar.eigen

structure VectorLaws where
  energy : VectorEnergy s
  J : energy.V → Faces → Flow
  coeff : ∀ v, energy.D v =ᵐ[μ] fun x => strain (J v x)
  trace : ∀ v, energy.div v =ᵐ[μ] fun x => (J v x).xx + (J v x).yy
  hessian : ∀ n, energy.D (energy.grad n) =ᵐ[μ] scalarStrain s (s.spectrum.f n)
  weakKernel : ∀ t : TensorL, (∀ v, ⟪t,energy.D v⟫ = 0) →
    ∃ h ∈ harmonicSpace (generator s).seed.disks, t =ᵐ[μ] h
  smooth : (Faces → Gauge.Jet) → Prop
  component : ∀ z, (generator s).seed.frame.vectors.smooth z →
    ∀ i, smooth (s.analysis.tiling.jet z i)
  star : ∀ {f}, smooth f → smooth (fun x => (f x).star)
  green : ∀ v {f k}, smooth f → smooth k →
    Vanishes μ (fun x => Gauge.green (J v x) (f x) (k x))
  grad : ∀ v {f k}, smooth f → smooth k → Vanishes μ (fun x =>
    driftGrad (J v x) (f x) (k x) + divW (J v x) * ((f x).u * (k x).u + (f x).v * (k x).v))
  val : ∀ v {f k}, smooth f → smooth k → Vanishes μ (fun x =>
    driftVal (J v x) (f x) (k x) + divW (J v x) * ((f x).f * (k x).f))
  tensor : ∀ v, TensorLaw (generator s).seed.disks (J v)

def shearTensor : TensorL := (shear_Lp s 2).toLp _

theorem shearTensor_ae : shearTensor s =ᵐ[μ] (fixedShear s).m := (shear_Lp s 2).coeFn_toLp

variable {s}
namespace VectorLaws
variable (a : VectorLaws s)

theorem gradient_zero (n : ℕ) :
    ⟪shearTensor s,a.energy.D (a.energy.grad n)⟫ = 0 := by
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) (test_zero s (s.spectrum.smooth n))
  filter_upwards [shearTensor_ae s,a.hessian n] with x hx hy
  rw [hx,hy]

def correction := a.energy.solve (shearTensor s)

theorem div_free : a.energy.div a.correction = 0 := by
  apply a.energy.incompressible _ _ a.gradient_zero
  intro n
  exact s.spectrum.scalar.zero.symm.le.trans (s.spectrum.scalar.monotone (Nat.zero_le n))

#print axioms div_free
end VectorLaws
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
