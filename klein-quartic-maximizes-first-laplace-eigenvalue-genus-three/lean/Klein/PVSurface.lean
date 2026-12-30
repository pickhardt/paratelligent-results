import PVGroup

/-! # Classical energy on the original area measure
The proportionality factor between area and Hausdorff measure is
arbitrary and positive. The test space need only contain normalized
solutions of the Poisson equation for centered Lipschitz sources. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]

def GradientFlow.scale {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f u w : X → ℝ} (v : GradientFlow μ f u w) (c : ℝ≥0∞) :
    GradientFlow (c • μ) f u w where
  φ := v.φ
  c := v.c
  start := v.start
  act := v.act
  law t := by rw [Measure.map_smul,v.law,withDensity_smul_measure]
  speed := v.speed
  chain := v.chain

structure Surface (X : Type) [MetricSpace X] where
  μ : @Measure X (borel X)
  D : (X → ℝ) → Prop
  gradient : (X → ℝ) → X → ℝ
  regular : ∀ u, D u → Along u (gradient u)
  mass : letI := borel X
         0 < μ.real univ
  c : ℝ≥0∞
  positive : 0 < c.toReal
  area : letI := borel X
         letI : BorelSpace X := ⟨rfl⟩
         (μH[2] : Measure X) = c • μ
  solve : letI := borel X
          ∀ (f : X → ℝ) (L : ℝ≥0), LipschitzWith L f → (∫ x, f x ∂μ) = 0 →
          ∃ u, D u ∧ (∫ x, u x ∂μ) = 0 ∧ Nonempty (GradientFlow μ f u (gradient u))

namespace Surface
variable (a : Surface X)

def values : Set ℝ :=
  letI := borel X
  {r | ∃ u, a.D u ∧ (∫ x, u x ∂a.μ) = 0 ∧ 0 < (∫ x, u x ^ 2 ∂a.μ) ∧
    (∫ x, a.gradient u x ^ 2 ∂a.μ) / (∫ x, u x ^ 2 ∂a.μ) = r}

def eigenvalue : ℝ := sInf a.values

variable [CompactSpace X]

def calculus : Calculus X where
  D := a.D
  gradient := a.gradient
  regular := a.regular
  area := by
    borelize X
    rw [measureReal_def,a.area,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
    exact mul_pos a.positive a.mass
  solve := by
    borelize X
    intro f L hf h
    rw [a.area,integral_smul_measure,smul_eq_mul] at h
    obtain ⟨u,hu,z,⟨v⟩⟩ := a.solve f L hf ((mul_eq_zero.mp h).resolve_left a.positive.ne')
    refine ⟨u,hu,?_,?_⟩
    · rw [a.area,integral_smul_measure,z,smul_zero]
    · rw [a.area]
      exact ⟨((v.scale a.c).toFlow (a.regular u hu).cont).motion hf.continuous⟩

theorem ratios : a.calculus.values = a.values := by
  borelize X
  unfold Calculus.values values
  simp only [a.area,integral_smul_measure,smul_eq_mul,
    mul_pos_iff_of_pos_left a.positive,mul_div_mul_left _ _ a.positive.ne',
    mul_eq_zero, a.positive.ne',false_or]
  rfl

theorem normalized : a.eigenvalue = a.calculus.eigenvalue :=
  congrArg sInf a.ratios.symm

theorem equality : a.eigenvalue = first X := a.normalized.trans a.calculus.equality

#print axioms equality
end Surface
end
end Klein.Hexagonal.Poisson
