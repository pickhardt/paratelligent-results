import RegOps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Signed Wirtinger coefficients of a sparse radial polynomial

The third variable is the squared radius. Both contributions to
each derivative are retained, including the chain rule term.
The imaginary coordinate of the Wirtinger derivative is negative. -/
namespace Bolza.Cert

def termX (t : Term) : Poly :=
  [((t.1.1-1,t.1.2.1,t.1.2.2),t.2 * t.1.1 / 2),
   ((t.1.1+1,t.1.2.1,t.1.2.2-1),t.2 * t.1.2.2)]

def termY (t : Term) : Poly :=
  [((t.1.1,t.1.2.1-1,t.1.2.2),-t.2 * t.1.2.1 / 2),
   ((t.1.1,t.1.2.1+1,t.1.2.2-1),-t.2 * t.1.2.2)]

def partialX (p : Poly) := norm (p.flatMap termX)
def partialY (p : Poly) := norm (p.flatMap termY)

noncomputable def evalDisk (p : Poly) (z : ℂ) : ℝ :=
  val z.re z.im (‖z‖^2) p

noncomputable def wirtinger (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨deriv (fun x : ℝ => f ⟨x,z.im⟩) z.re / 2,
    -(deriv (fun y : ℝ => f ⟨z.re,y⟩) z.im) / 2⟩
end Bolza.Cert
