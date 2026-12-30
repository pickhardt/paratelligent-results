import EighteenResponse

/-! # The exponential remainder in the marked metric -/
namespace Bolza.Green
open MeasureTheory Deformation
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

structure Maximum (t G : ℝ) where
  e : ℝ
  h : ℝ
  limits : 0 ≤ e ∧ e ≤ 0.287*t^2 ∧ 0 ≤ h ∧ (1-0.287*t^2)*Real.exp h ≤ 1
  area : G*t^4 ≤ Real.sqrt (4*Real.pi) * |(1-e)*(Real.exp h-1)-h|

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ ν : Measure X} [IsFiniteMeasure μ] {t z w G : ℝ}
    (d : Metric μ ν t)

def remainder (x : X) :=
  (1-‖d.bel x‖^2)*(Real.exp (2*d.u x)-1)-2*d.u x

omit [BorelSpace X] [IsFiniteMeasure μ] in
theorem exists_peak (c : Continuous (remainder d)) :
    ∃ x : X, ∀ y : X, |remainder d y| ≤ |remainder d x| := by
  obtain ⟨a,_⟩ := d.max
  obtain ⟨x,_,h⟩ := isCompact_univ.exists_isMaxOn ⟨a,Set.mem_univ _⟩ c.abs.continuousOn
  exact ⟨x,fun y => h (Set.mem_univ y)⟩

def maximum (c : Continuous (remainder d))
    (norm : (∫ x, (remainder d x)^2 ∂μ) = (G*t^4)^2) : Maximum t G := by
  let x := Classical.choose (exists_peak d c)
  have h : ∀ y : X, |remainder d y| ≤ |remainder d x| := Classical.choose_spec (exists_peak d c)
  refine ⟨‖d.bel x‖^2,2*d.u x,⟨sq_nonneg _,?_,?_,(d.exp_bounds x).2⟩,?_⟩
  · have e := d.factor x
    unfold margin at e
    linarith
  · exact Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (d.exp_bounds x).1)
  · change G*t^4 ≤ Real.sqrt (4*Real.pi) * |remainder d x|
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (Real.sqrt (4*Real.pi)),Real.sq_sqrt (by positivity),← norm]
    have i := (c.pow 2).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have bound : (∫ y, (remainder d y)^2 ∂μ) ≤ ∫ _ : X, |remainder d x|^2 ∂μ := by
      exact integral_mono i (integrable_const _) (fun y => by
        change (remainder d y)^2 ≤ |remainder d x|^2
        rw [sq_abs]
        exact sq_le_sq.mpr (h y))
    rwa [integral_const,smul_eq_mul,d.total] at bound

namespace System
attribute [local instance] nh ih nl il
variable (a : System t z w)

def conf (m : Maximum t a.G) : ConformalData t z w where
  u := a.u
  g := a.g
  G := a.G
  odd := a.sourceNorm
  s := a.s
  plus := a.plus
  minus := ‖a.grad.df - a.grad.dh‖
  r := a.r
  even := a.rPlus
  g₀ := a.g₀
  s₀ := a.s₀
  e := m.e
  h := m.h
  maximum := m.limits
  area := m.area
  test := a.test
  split := a.split
  total := a.total
  linear := a.linear
  odd_grad := a.gradient
  residual := a.error
  pair := a.evenError

#print axioms conf
#print axioms maximum
end System
end
end Bolza.Green
