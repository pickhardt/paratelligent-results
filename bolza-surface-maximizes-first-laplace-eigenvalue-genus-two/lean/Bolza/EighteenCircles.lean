import EighteenMassTriple
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Circular averages of the first three modes

Only the classical radial equation and polar area formula enter.
The test direction at x is the vector of the three evaluations at x.
It need not be divided by its length. -/
namespace Bolza.MassField
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 14000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {lam : ℝ}

def lin (φ : Fin 3 → C(X,ℝ)) (v : Fin 3 → ℝ) :=
  v 0 • φ 0 + v 1 • φ 1 + v 2 • φ 2

structure Circles (μ : Measure X) [IsFiniteMeasure μ] (φ : Fin 3 → C(X,ℝ)) (lam : ℝ) where
  norm : ∀ v : Fin 3 → ℝ, areaInt μ ((lin φ v)^2) = v 0^2 + v 1^2 + v 2^2
  σ : X → ℝ → Measure X
  prob : ∀ x r, r ∈ Set.Icc (0:ℝ) 1 → IsProbabilityMeasure (σ x r)
  region : X → Set X
  polar : ∀ x (h : C(X,ℝ)),
    IntervalIntegrable (fun r => Real.sinh r * (∫ z, h z ∂σ x r)) volume 0 1 ∧
    2*Real.pi*(∫ r in (0:ℝ)..1, Real.sinh r * (∫ z, h z ∂σ x r)) =
      ∫ z in region x, h z ∂μ
  b : ℝ → ℝ
  v : ℝ → ℝ
  initial : b 0 = 1
  zero : v 0 = 0
  db : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt b (v s) s
  dv : ∀ s ∈ Set.Ioc (0:ℝ) 1, HasDerivAt v (-lam*b s - Real.cosh s / Real.sinh s * v s) s
  cv : ContinuousOn v (Set.Icc 0 1)
  means : ∀ x i r, r ∈ Set.Icc (0:ℝ) 1 → (∫ z, φ i z ∂σ x r) = φ i x*b r

namespace Circles
variable {φ : Fin 3 → C(X,ℝ)} (a : Circles μ φ lam)
include a

theorem unit : areaInt μ (MassField.sq φ) = 1 := by
  have i : areaInt μ (φ 0 ^ 2) = 1 := by simpa [lin] using a.norm ![1,0,0]
  have j : areaInt μ (φ 1 ^ 2) = 1 := by simpa [lin] using a.norm ![0,1,0]
  have k : areaInt μ (φ 2 ^ 2) = 1 := by simpa [lin] using a.norm ![0,0,1]
  rw [MassField.sq,map_smul,map_add,map_add,smul_eq_mul,i,j,k]
  norm_num

theorem meanSq (x : X) (u : Fin 3 → ℝ) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ((lin φ u) x*a.b r)^2 ≤ ∫ z, ((lin φ u)^2) z ∂a.σ x r := by
  letI := a.prob x r hr
  have m : areaInt (a.σ x r) (lin φ u) = (lin φ u) x*a.b r := by
    have h (i : Fin 3) : areaInt (a.σ x r) (φ i) = φ i x*a.b r := a.means x i r hr
    unfold lin
    rw [map_add,map_add,map_smul,map_smul,map_smul,h,h,h]
    simp only [smul_eq_mul,ContinuousMap.add_apply,ContinuousMap.smul_apply]
    ring
  have one : areaInt (a.σ x r) ((1:C(X,ℝ))^2) = 1 := by
    rw [one_pow]
    change (∫ _ : X, (1:ℝ) ∂a.σ x r) = 1
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  have h := cs (a.σ x r) (lin φ u) 1
  rw [mul_one,m,one,mul_one] at h
  exact h

theorem upper (x : X) (u : Fin 3 → ℝ) :
    2*Real.pi*(∫ r in (0:ℝ)..1, Real.sinh r * (∫ z, ((lin φ u)^2) z ∂a.σ x r)) ≤
      u 0^2 + u 1^2 + u 2^2 := by
  rw [(a.polar x ((lin φ u)^2)).2,← a.norm u]
  exact setIntegral_le_integral (int μ ((lin φ u)^2)) (Filter.Eventually.of_forall
    (fun z => by simp only [ContinuousMap.pow_apply]; exact sq_nonneg _))

#print axioms meanSq
#print axioms upper
end Circles
end
end Bolza.MassField
