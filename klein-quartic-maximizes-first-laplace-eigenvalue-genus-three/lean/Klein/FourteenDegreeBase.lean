import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.Real
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.NormNum

/-! Brouwer degree for a continuous map on the closure of a bounded
open set. The only external properties are local constancy off the
boundary image and the signed count for a finite regular fiber
(Benevieri, Furi, Pera and Spadini, Theorems 3.13 and 3.15).
A value assigned on the boundary image is immaterial. -/
namespace Klein
open Metric Set
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

structure BrouwerDegree (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  value : (E → E) → Set E → E → ℤ
  constancy : ∀ F U, IsOpen U → IsCompact (closure U) → ContinuousOn F (closure U) →
    IsLocallyConstant (fun y : ↥((F '' frontier U)ᶜ) => value F U y.val)
  count : ∀ F U, IsOpen U → IsCompact (closure U) → ContinuousOn F (closure U) →
    ∀ y, y ∉ F '' frontier U → ∀ t : Finset E,
      (∀ z, z ∈ t ↔ z ∈ U ∧ F z = y) →
      (∀ z ∈ t, ∃ J : E ≃L[ℝ] E, HasFDerivAt F (J : E →L[ℝ] E) z) →
      value F U y = ∑ z ∈ t,
        if 0 < LinearMap.det (fderiv ℝ F z).toLinearMap then (1 : ℤ) else -1

/-- The three fields used by the genus-three localization argument. -/
structure DegreeData {H M : Type} (f : H → M) (radius : H → ℝ) (origin : H)
    (path : ℝ → M) where
  degree : M → ℤ
  index : (∀ h, f h = f origin → h = origin) → degree (f origin) ≠ 0
  invariant : (∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h, radius h = 0.14 → f h ≠ path s) →
    degree (path 0) = degree (path 1)
  existence : ∀ p, degree p ≠ 0 → ∃ h, f h = p

/-- The harmonic parameter is encoded by the radius 0.14 ball in its
normed tangent space. Only its marked coordinates are differentiated.
The extension of the coordinate map outside the closed ball is arbitrary. -/
structure HarmonicBall {H M : Type} (f : H → M) (radius : H → ℝ) (origin : H)
    (path : ℝ → M) (coord : M → Fin 12 → ℝ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  encode : H ≃ closedBall (0 : E) 0.14
  center : (encode origin).val = 0
  norm_eq : ∀ h, ‖(encode h).val‖ = radius h
  marked : Function.Injective coord
  straight : ∀ s ∈ Icc (0 : ℝ) 1,
    coord (path s) = (1 - s) • coord (path 0) + s • coord (path 1)
  F : E → Fin 12 → ℝ
  agrees : ∀ h, F (encode h).val = coord (f h)
  cont : ContinuousOn F (closedBall (0 : E) 0.14)
  J : E ≃L[ℝ] (Fin 12 → ℝ)
  regular : HasFDerivAt F (J : E →L[ℝ] (Fin 12 → ℝ)) 0

end
end Klein
