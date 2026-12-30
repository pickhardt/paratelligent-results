import GLCompare
import LinkResults
import Cluster
import Mathlib.Data.Real.Pi.Bounds

/-! The two stress tests and the projected trial functions have a common
center. A second use of the local inequality improves the radius once
the spectral cutoff is imposed. -/
namespace Klein.Stability
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
structure Center (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : ℝ) where
  col : FixedColumn μ ν g
  plus : CertifiedClass col.column.localColumn Column.fixedClassModel true
  minus : CertifiedClass col.column.localColumn Column.fixedClassModel false

variable {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g t eig : ℝ}

abbrev Center.Trial (a : Center μ ν g) (t eig : ℝ) :=
  Direction μ a.col.surface.coord a.col.column.localColumn a.plus.component a.minus.component t eig

theorem Center.area (a : Center μ ν g) : a.col.column.localColumn.area ≤ 25.2 := by
  change μ.real Set.univ ≤ 25.2
  rw [a.col.surface.area]
  linarith only [Real.pi_lt_d2]

theorem Center.tight (a : Center μ ν g) :
    2.67793290664785 < g ∧ g < 2.67793290664788 := by
  let p := a.col.column.localColumn.projection
  have h : 0 < p.normY := by linarith [p.size]
  have e : |g-p.l| *p.normY ≤ 1/10^39 + 6/10^26 := by
    apply le_of_mul_le_mul_right _ h
    simpa only [pow_two, mul_assoc] using p.residual
  have r := mul_le_mul_of_nonneg_left p.size (abs_nonneg (g-p.l))
  constructor <;> linarith only [p.decimal.1,p.decimal.2,e,r,le_abs_self (g-p.l),
    neg_le_abs (g-p.l)]

theorem microscopic (ht : 0 < t) (hu : t ≤ 0.065) (top : g < 2.67793290664788)
    (hi : G ≤ eig) (hl : loss t < g - eig) :
    t < 0.00000000182 ∧ 0.02633*t < g - eig := by
  unfold G at hi
  have rough : t ≤ 0.000000023 := by
    linarith only [linear_loss ht.le hu,hl,top,hi]
  have slope : 0.02633*t ≤ loss t := by
    unfold loss
    linarith only [ht,mul_le_mul_of_nonneg_left rough ht.le]
  exact ⟨by linarith only [slope,hl,top,hi],slope.trans_lt hl⟩

theorem Center.fall (a : Center μ ν g) (d : a.Trial t eig)
    (ht : 0 < t) (hu : t ≤ 0.065) : loss t < g - eig :=
  d.drop a.area ht hu

#print axioms Center.tight
#print axioms Center.fall
#print axioms microscopic
end
end Klein.Stability
