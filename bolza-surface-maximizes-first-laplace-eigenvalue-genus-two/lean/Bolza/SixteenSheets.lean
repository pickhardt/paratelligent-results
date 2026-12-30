import SixteenMoments
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Radial functions summed over the sheets of an immersed tube

Each entry is the rescaled unsigned distance and the outward unit
normal in an orthonormal tangent frame. No disjointness is required.
At zero distance the derivative of an even profile vanishes.
-/
namespace Bolza.Tube
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section

abbrev Sheet := ℝ × ℂ
variable {X : Type}

def push (l : X → List Sheet) (f : ℝ → ℝ) (x : X) :=
  ((l x).map (fun s => f s.1)).sum

def gradient (l : X → List Sheet) (f : ℝ → ℝ) (x : X) : ℂ :=
  ((l x).map (fun s => (deriv f s.1 / R) • s.2)).sum

def traceSheets (l : X → List Sheet) (H : X → ℝ → ℂ → ℝ) (x : X) :=
  ((l x).map (fun s => H x s.1 s.2)).sum

def Profile (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ (∀ t, f (-t) = f t) ∧ ∀ t, 1 < |t| → f t = 0

/-- The differential is in centered orthonormal coordinates. -/
def COne (chart : X → ℂ → X) (F : X → ℝ) (G : X → ℂ) : Prop :=
  ∀ x, ContDiffAt ℝ 1 (fun z => F (chart x z)) 0 ∧
    HasFDerivAt (fun z => F (chart x z)) (innerSL ℝ (G x)) 0

theorem trace_gradient (l : X → List Sheet) (f : ℝ → ℝ) (x : X) :
    traceSheets l (fun y t v => (deriv f t / R) * ⟪v, gradient l f y⟫_ℝ) x =
      ‖gradient l f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  generalize he : gradient l f x = g
  unfold traceSheets
  simp only [he]
  conv_rhs => lhs; rw [← he]
  unfold gradient
  induction l x with
  | nil => simp
  | cons a b ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      inner_add_left, real_inner_smul_left, ih]

end
end Bolza.Tube
