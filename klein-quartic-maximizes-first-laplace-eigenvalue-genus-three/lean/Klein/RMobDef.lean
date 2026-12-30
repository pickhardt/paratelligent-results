import QDisks

/-! Disk motions parametrized by the image of the center and a unit tangent direction. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000


structure Motion where
  origin : ℂ
  phase : ℂ
  inside : ‖origin‖ < 1
  unit : ‖phase‖ = 1

namespace Motion
def atZ (f : Motion) (z : ℂ) :=
  (f.origin + f.phase*z)/(1+conj f.origin*(f.phase*z))

theorem zero (f : Motion) : f.atZ 0 = f.origin := by simp [atZ]

end Motion
end
end Klein.Stability.Tiles.Triangulation
