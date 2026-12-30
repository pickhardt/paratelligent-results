import HPeriod
import HUConformal
import HFourier
import HWPair

/-! # The 21 curves on the outer annulus

The same component functions occur in the collar expansions, the
differential of the length function and the deformed speed. We use
the conformal equation on the base surface and its restriction to
the parametrized cores. -/
namespace Klein.Core
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 34000

structure Annulus (t L : ℝ) (x : Box.Point) where
  surface : Conformal t L
  X : ℕ → ℝ → ℝ
  Y : ℕ → ℝ → ℝ
  regular : ∀ i ∈ range 21, ContinuousOn (X i) (Icc 0 L) ∧ ContinuousOn (Y i) (Icc 0 L)
  frame : ∀ i ∈ range 21, ∀ s ∈ Icc 0 L, X i s ^ 2 + Y i s ^ 2 = surface.e (surface.path i s)
  core : CoreData t L X Y
  variation : Wolpert t (fun i => ∫ s, X i s ∂arc L)
  period : ∀ i ∈ range 21, Period L (X i) (Y i) (surface.u i) x

variable {t L : ℝ} {x : Box.Point}

def Annulus.trial (a : Annulus t L x) : Trial t L x where
  X := a.X
  Y := a.Y
  u := a.surface.u
  z := a.surface.z
  smooth i h := ⟨(a.regular i h).1,(a.regular i h).2,a.surface.smooth i h⟩
  bound i h s hs := by
    refine ⟨?_,a.surface.bound i h s hs⟩
    apply le_of_sq_le_sq _ (by linarith only [a.surface.ht])
    rw [sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg (a.Y i s))).trans
      ((a.frame i h s hs).le.trans (a.surface.small _))
  marked i h := (a.period i h).marked a.surface.hL.le (a.regular i h).1 (a.regular i h).2
    (a.surface.smooth i h)
  trace := a.surface.trace
  tangent := a.variation.pair
  invariant := a.core.invariant
  fourier := a.core.fourier

#print axioms Annulus.trial
end
end Klein.Core
