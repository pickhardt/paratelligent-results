import NineteenSurface
import NineteenAction

/-! # Spectral blocks of the surface symmetries

The pullback of a smooth eigenfunction is again a smooth eigenfunction
if the disk Laplacian commutes with pullback. Testing its weak equation
gives vanishing coefficients outside the eigenvalue. The constant
coordinate is handled directly on almost-everywhere representatives. -/
namespace Bolza.Quasi.Surface
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {p : X → ℂ → X} {μ : Measure X} [IsFiniteMeasure μ]

theorem Resolution.block (s : Resolution μ p) (frame : Mirrors.Frame μ) (r : Fin 3)
    (h : ∀ f, C2 p f → C2 p (f ∘ frame.g r) ∧
      ∀ x, lap p (f ∘ frame.g r) x = lap p f (frame.g r x))
    (i j : ℕ) (ne : withZero s.lam i ≠ withZero s.lam j) :
    ⟪s.b.fn i, frame.pull r (s.b.fn j)⟫_ℝ = 0 := by
  cases j with
  | zero =>
    have fix : frame.pull r (s.b.fn 0) = s.b.fn 0 := by
      apply Lp.ext
      filter_upwards [frame.pull_ae r (s.b.fn 0),
        (frame.mp r).quasiMeasurePreserving.ae s.constant,s.constant] with x e hx hx'
      exact e.trans (hx.trans hx'.symm)
    rw [fix]
    exact s.b.orthogonal.inner_eq_zero (fun e => ne (congrArg (withZero s.lam) e))
  | succ k =>
    let f := s.φ k ∘ frame.g r
    obtain ⟨reg,comm⟩ := h _ (s.smooth k)
    have rep : (⇑(frame.pull r (s.b.fn (k+1)))) =ᵐ[μ] f := by
      filter_upwards [frame.pull_ae r (s.b.fn (k+1)),
        (frame.mp r).quasiMeasurePreserving.ae (s.version k)] with x e hx
      exact e.trans hx
    have res : (⇑(0 : Lp ℝ 2 μ)) =ᵐ[μ] fun x => lap p f x - s.lam k * f x := by
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with x e
      rw [e,Pi.zero_apply]
      unfold f
      rw [comm,s.eigen,Function.comp_apply,sub_self]
    have coeff := (s.integration μ).weak (s.calculus.weak reg) rep res i
    rw [inner_zero_right] at coeff
    exact (mul_eq_zero.mp coeff.symm).resolve_left (sub_ne_zero.mpr ne)

#print axioms Resolution.block
end
end Bolza.Quasi.Surface
