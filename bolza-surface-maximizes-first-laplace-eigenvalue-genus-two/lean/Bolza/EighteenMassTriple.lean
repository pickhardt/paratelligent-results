import EighteenMassBase

/-! # Squared norms of the trial triples

All three components are averaged against the same reference measure.
The density sample is obtained from three component errors at a
point of largest absolute deviation of the projected density.
-/
namespace Bolza.MassField
noncomputable section
open MeasureTheory
set_option maxHeartbeats 2000000

variable {X : Type} [TopologicalSpace X]

def sq (φ : Fin 3 → C(X,ℝ)) : C(X,ℝ) :=
  (3:ℝ)⁻¹ • (φ 0 ^ 2 + φ 1 ^ 2 + φ 2 ^ 2)

def cross (φ ψ : Fin 3 → C(X,ℝ)) : C(X,ℝ) :=
  ((2:ℝ)/3) • (φ 0 * ψ 0 + φ 1 * ψ 1 + φ 2 * ψ 2)

theorem sq_nonneg' (φ : Fin 3 → C(X,ℝ)) (x : X) : 0 ≤ sq φ x := by
  simp only [sq,ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.pow_apply,smul_eq_mul]
  positivity

theorem cross_le (φ ψ : Fin 3 → C(X,ℝ)) (x : X) :
    cross φ ψ x ^ 2 ≤ 4 * sq φ x * sq ψ x := by
  simp only [sq,cross,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.pow_apply,smul_eq_mul]
  linarith only [sq_nonneg (φ 0 x * ψ 1 x - φ 1 x * ψ 0 x),
    sq_nonneg (φ 0 x * ψ 2 x - φ 2 x * ψ 0 x),sq_nonneg (φ 1 x * ψ 2 x - φ 2 x * ψ 1 x)]

theorem expand (φ ψ : Fin 3 → C(X,ℝ)) : sq (φ+ψ) = sq φ + cross φ ψ + sq ψ := by
  ext x
  simp only [sq,cross,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.pow_apply,smul_eq_mul,Pi.add_apply]
  ring

structure PointSample (n err v : ℝ) where
  point : ℂ
  inside : ‖point‖ ^ 2 ≤ 0.17
  orig : Fin 3 → ℝ
  proj : Fin 3 → ℝ
  radius : ℝ
  loss : 2 * 0.535 * radius ≤ err
  before : ∀ i, |orig i| ≤ 0.535
  after : ∀ i, |proj i| ≤ 0.535
  distance : ∀ i, |proj i - orig i| ≤ radius
  raw : Radial.density point n = (orig 0 ^ 2 + orig 1 ^ 2 + orig 2 ^ 2)/3
  value : v = (proj 0 ^ 2 + proj 1 ^ 2 + proj 2 ^ 2)/3

theorem PointSample.error {n err v : ℝ} (q : PointSample n err v) :
    |v - Radial.density q.point n| ≤ err := by
  have h (i : Fin 3) : |q.proj i ^ 2 - q.orig i ^ 2| ≤ err := by
    rw [sq_sub_sq,abs_mul]
    have hs : |q.proj i + q.orig i| ≤ 2 * 0.535 := by
      linarith only [abs_add_le (q.proj i) (q.orig i),q.before i,q.after i]
    exact (mul_le_mul hs (q.distance i) (abs_nonneg _) (by norm_num)).trans q.loss
  conv_lhs => arg 1; lhs; rw [q.value]
  rw [q.raw]
  have h₀ := abs_le.mp (h 0)
  have h₁ := abs_le.mp (h 1)
  have h₂ := abs_le.mp (h 2)
  exact abs_le.mpr ⟨by linarith only [h₀.1,h₁.1,h₂.1], by linarith only [h₀.2,h₁.2,h₂.2]⟩

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

def means (f : Fin 3 → C(X,ℝ)) (m : C(X,ℝ)) : ℝ :=
  ((areaInt μ (m*f 0))^2 + (areaInt μ (m*f 1))^2 + (areaInt μ (m*f 2))^2)/3

theorem meansBound (f : Fin 3 → C(X,ℝ)) (m : C(X,ℝ)) (vol : areaInt μ 1 = 4 * Real.pi)
    (zero : ∀ i, areaInt μ (f i) = 0) {s : ℝ} (control : ∀ x, |m x - 1| ≤ s) :
    means μ f m ≤ 4*Real.pi*s^2*areaInt μ (sq f) := by
  unfold means sq
  rw [map_smul,map_add,map_add,smul_eq_mul]
  have h (i : Fin 3) := massCenter μ (f i) m vol (zero i) control
  linarith only [h 0,h 1,h 2]

end
end Bolza.MassField
