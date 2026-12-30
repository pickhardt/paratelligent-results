import IJetShift
import Mathlib.MeasureTheory.Function.L2Space

/-! # The raising and lowering calculus on smooth sections

Weights are nonnegative. We use only first-order rules, the curvature
commutator, and a single-step adjoint formula. The Hermitian integral
is linear in the first entry. -/
namespace Bolza.Crossing.Moment
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def dot (μ : Measure X) (f g : X → ℂ) := ∫ x, f x * star (g x) ∂μ

structure Ladder (μ : Measure X) where
  S : ℕ → (X → ℂ) → Prop
  R : ℕ → (X → ℂ) → X → ℂ
  L : ℕ → (X → ℂ) → X → ℂ
  bounded : ∀ n f, S n f → MemLp f ⊤ μ
  up : ∀ n f, S n f → S (n+1) (R n f)
  low : ∀ n f, S (n+1) f → S n (L (n+1) f)
  scale : ∀ n f (t : ℝ), S n f → R n (t • f) = t • R n f
  adj : ∀ n f g, S n f → S (n+1) g → dot μ (R n f) g = dot μ f (L (n+1) g)
  comm : ∀ n f, S (n+1) f → L (n+2) (R (n+1) f) =
    R n (L (n+1) f) + (2*((n:ℝ)+1)) • f
  mul : ∀ m n f g, S m f → S n g → S (m+n) (f*g)
  raise_mul : ∀ m n f g, S m f → S n g → R (m+n) (f*g) = R m f * g + f * R n g
  lower_mul : ∀ m n f g, S (m+1) f → S (n+1) g →
    L (m+1+(n+1)) (f*g) = L (m+1) f * g + f * L (n+1) g
  mixed : ∀ m f g, S (m+1) f → S 1 g → S m (f * star g)
  hol : ∀ m f g, S (m+1) f → S 1 g → L 1 g = 0 →
    R m (f * star g) = R (m+1) f * star g

namespace Ladder
variable (A : Ladder μ)
def tower (f : X → ℂ) : ℕ → X → ℂ
  | 0 => f
  | n+1 => A.R n (tower f n)

structure Generated (u : ℕ → X → ℂ) : Prop where
  base : A.S 1 (u 0)
  hol : A.L 1 (u 0) = 0
  next : ∀ n, A.R (n+1) (u n) = u (n+1)

end Ladder
end
end Bolza.Crossing.Moment
