import LocalProjection

namespace Klein
set_option maxHeartbeats 1000000

/-- One class component of the simultaneous twist. The collar inequality is
written after substituting Wolpert duality, gradient norm = twice twist norm.
The projected mirror counts both banks. The class operator doubles the
component it retains, and vanishes on the other component. -/
structure ClassComponent {g : ℝ} (c : LocalColumn g) where
  scale : ℝ
  twist : ℝ
  part : ℝ
  collar : ℝ
  observed : ℝ
  tested : ℝ
  mirror : ℝ
  error : ℝ
  nonneg : 0 ≤ scale
  orthogonal : part ≤ twist
  constantMode : 4*twist^2*collar ≤ 8.72
  collarLower : 1.34 ≤ collar
  computed : 280^2 < observed^2
  norm : 0 ≤ observed
  quadrature : observed ≤ tested + 1/10^30
  expansion : error ≤ 4*600*c.E.q + 2*c.E.q^2
  perturbation : tested ≤ 2*mirror + 6*error
  banks : mirror = 2*scale*part

def ClassComponent.classTest {g : ℝ} {c : LocalColumn g} (a : ClassComponent c) :
    ClassTest where
  scale := a.scale
  twist := a.twist
  observed := a.observed
  error := a.error
  size := by
    by_contra! h
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.28) h.le 2
    linarith only [a.constantMode,t,
      mul_le_mul_of_nonneg_left a.collarLower (sq_nonneg a.twist)]
  nonneg := a.nonneg
  computed := by
    by_contra! h
    linarith only [a.computed,pow_le_pow_left₀ a.norm h 2]
  projection := by
    linarith only [a.expansion,c.boundaryGradient,
      pow_le_pow_left₀ c.E.q0 c.boundaryGradient 2]
  transfer := by
    linarith only [a.quadrature,a.perturbation,a.banks,
      mul_le_mul_of_nonneg_left a.orthogonal a.nonneg]

#print axioms ClassComponent.classTest
end Klein
