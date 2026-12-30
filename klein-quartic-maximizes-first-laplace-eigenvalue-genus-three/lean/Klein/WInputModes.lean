import WRealize
import WSystem
import WZero

/-! Regularity is needed only for individual scalar first eigenfunctions.
Only the scalar values are compared, as L² classes. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

open Hurwitz DeckFrame _root_.Metric
attribute [local instance] faces_full
variable {g : ℝ}

def Lift (w : D) : Prop :=
  ∃ v : ℂ → ℝ, ContDiffOn ℝ 2 v (ball (0:ℂ) 1) ∧
    (∀ y t, ‖y‖ < 1 → ‖t‖ < 1 → Related gamma y t → v y = v t) ∧
    ∀ᵐ x ∂μ, valL w.val x = v (place x.1 x.2.val)

namespace Coding
variable (c : Coding) (a : Laws)

theorem unit (b : Eigenbasis g) :
    ∃ r, ∀ x, (c.reader a).value ((c.system a b).mode 0) x = r :=
  (c.reader a).zero_mode (c.system a b) (c.smooth a)

#print axioms unit
end Coding
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
