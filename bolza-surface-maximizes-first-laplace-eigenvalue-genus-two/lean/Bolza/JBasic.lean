import IGreenStokes
import ILadder
import HCurve
import IGreenSpectral

/-! The local representative of a weight-n field is expressed in the
holomorphic trivialization. Differentiation at the center fixes the scale. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)

def localF (n : ℕ) (f : X → ℂ) (x : X) (z : ℂ) :=
  deriv (transition c x z) z ^ n * f (p x z)

def R (n : ℕ) (f : X → ℂ) (x : X) := D (-I) (localF c n f x) 0
def L (n : ℕ) (f : X → ℂ) (x : X) := -D I (localF c n f x) 0

def Reg (k : WithTop ℕ∞) (n : ℕ) (f : X → ℂ) := ∀ x, ContDiffAt ℝ k (localF c n f x) 0

theorem origin (n : ℕ) (f : X → ℂ) (x : X) : localF c n f x 0 = f x := by
  rw [localF,transition_at_origin,one_pow,one_mul,c.center]

theorem zero (f : X → ℂ) (x : X) : localF c 0 f x = f ∘ p x := by
  funext z
  simp [localF]

theorem one (f : X → ℂ) (x : X) : localF c 1 f x = diskForm c f x := by
  funext z
  simp [localF,diskForm]

def raiseLocal (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  D (-I) f z - (n:ℂ) * connection z * f z

def lowerLocal (f : ℂ → ℂ) (z : ℂ) := -(gap z ^ 2 * D I f z)
end
end Bolza.Crossing.DiskOps
