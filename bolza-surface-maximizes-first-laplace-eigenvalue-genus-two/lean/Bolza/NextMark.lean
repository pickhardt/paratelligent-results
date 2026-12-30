import NextOctagon
import NextProjective
import NextDivide

/-! # Descending the mirror action through the ordinary octagon quotient -/
namespace Bolza.Quasi.Mirrors.Oct
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
variable {X : Type} {f : ℂ → X}

theorem conjugation (j : Fin 8) (z : ℂ) (h : ‖z‖ < 1) :
    circle (move j z) = path (conjugates j) (circle z) :=
  circle_move j (projective j) h

theorem ordinary_iff : Octagon f ↔ AxialQuotient f := equivalent conjugation

theorem Octagon.mark (h : Octagon f) : Mark f := (descent conjugation h).mark

#print axioms conjugation
#print axioms ordinary_iff
#print axioms Octagon.mark
end Bolza.Quasi.Mirrors.Oct
