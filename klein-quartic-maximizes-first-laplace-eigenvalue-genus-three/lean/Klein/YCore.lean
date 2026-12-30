import YBochner
import YGradient

/-! # The completion of the test fields
The Hilbert norm is the ordinary graph norm of the covariant first jet.
The infinitesimal strain is the concrete projection onto its trace-free
symmetric entries. -/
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

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
namespace WeakJet

structure CoreData where
  tests : Submodule ℝ Space
  bochner : BochnerOn tests
  gradients : ∀ n, ∃ w ∈ tests, read w =ᵐ[μ] gradientJet s n
  adjoint : ∀ v ∈ tests, ∀ n w, read w =ᵐ[μ] gradientJet s n →
    ⟪X v,X w⟫ + ⟪Y v,Y w⟫ = -⟪div v,s.spectrum.cutBasis n⟫

variable {s}
namespace CoreData
variable (a : CoreData s)

abbrev Domain := a.tests.topologicalClosure

def grad (n : ℕ) : a.Domain :=
  ⟨(a.gradients n).choose,a.tests.le_topologicalClosure (a.gradients n).choose_spec.1⟩

theorem grad_ae (n : ℕ) : read (a.grad n) =ᵐ[μ] gradientJet s n :=
  (a.gradients n).choose_spec.2

theorem curl_grad (n : ℕ) : curl (a.grad n) = 0 := by
  apply Lp.ext
  filter_upwards [curl_ae (a.grad n),a.grad_ae n,Lp.coeFn_zero ℝ 2 μ] with x c d e
  rw [c,d,e,mixed_equal,sub_self]
  rfl

theorem strain_grad (n : ℕ) :
    D (a.grad n) =ᵐ[μ] scalarStrain s (s.spectrum.f n) := by
  filter_upwards [D_ae (a.grad n),a.grad_ae n] with x c d
  rw [c,d,strain_gradient]

theorem weak_adjoint (v : a.Domain) (n : ℕ) :
    ⟪X v,X (a.grad n)⟫ + ⟪Y v,Y (a.grad n)⟫ = -⟪div v,s.spectrum.cutBasis n⟫ :=
  adjoint_limit _ _ (fun w h => a.adjoint w h n _ (a.grad_ae n)) v

theorem weitzenbock (v w : a.Domain) : 4 * ⟪D v,D w⟫ = ⟪v,w⟫ := by
  rw [polarization]
  have h := a.bochner.bilinear v w
  change ⟪v.val,w.val⟫ = _ at h
  change _ = ⟪v.val,w.val⟫
  linarith only [h]

#print axioms weitzenbock
end CoreData
end WeakJet
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
