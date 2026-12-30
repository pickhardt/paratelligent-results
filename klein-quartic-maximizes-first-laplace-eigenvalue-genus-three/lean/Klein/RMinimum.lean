import RHurwitz

/-! The arithmetic trace bound is attained in the principal congruence
subgroup of the order. This does not assert membership in a deck group. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

namespace Hurwitz

/-- Coordinates of the correction term in the principal element
`1 + (x-2) * shortElement`. The fourth coordinate vanishes. -/
def shortElement : Hurwitz where
  a x := -2*x-x^2
  b x := -3-7*x-3*x^2
  c x := 3+9*x+4*x^2
  d _ := 0
  ia := ⟨0,-2,-1,fun x _ => by norm_num; ring⟩
  ib := ⟨-3,-7,-3,fun x _ => by norm_num; ring⟩
  ic := ⟨3,9,4,fun x _ => by norm_num⟩
  id := ⟨0,0,0,fun x _ => by simp⟩

theorem shortElement_spec (e : ℝ) (he : cubic e = 0) :
    shortElement.principal.nrd e = 1 ∧
    shortElement.principal.trace e = -(2+3*e+e^2) := by
  unfold cubic at he
  simp only [nrd,trace,principal,shortElement,t]
  constructor
  · linear_combination (-12*e^5-7*e^4+98*e^3+52*e^2-197*e-102) * he
  · linear_combination 2 * he

theorem minimum_witness : ∃ q : Hurwitz, ∀ e : ℝ, cubic e = 0 →
    q.principal.nrd e = 1 ∧ q.principal.trace e = -(2+3*e+e^2) :=
  ⟨shortElement, shortElement_spec⟩

#print axioms minimum_witness
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
