import TwentyAxesAngular

/-! # Equivariance at the base center

The two straight symmetries act exactly on the nine polynomial components.
These identities hold throughout the plane and include the center. -/
namespace Bolza.Quasi.Mirrors
open Radial Angular
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000

theorem bareT_star (z : ℂ) : bareT (star z) = T 0 (bareT z) := by
  funext i
  fin_cases i
  · exact star_re (expansion lT) T1 z
  · exact star_im (expansion lT) T1 z 2
  · exact star_re (expansion lT) T3 z

theorem bareU_star (z : ℂ) : bareU (star z) = U 0 (bareU z) := by
  funext i
  fin_cases i
  · exact star_re (expansion lU) U01 z
  · exact star_im (expansion lU) U01 z 1
  · exact star_re (expansion lU) U23 z
  · exact star_im (expansion lU) U23 z 3

theorem bareE_star (z : ℂ) : bareE (star z) = E 0 (bareE z) := by
  funext i
  fin_cases i
  · exact star_re (expansion lE) E1 z
  · exact star_re (expansion lE) E2 z

theorem bareT_spin (z : ℂ) : bareT (spin z) = T 1 (bareT z) := by
  have h := Angular.pair (expansion lT) T1 z turn2 (by decide)
  have g := Angular.real (expansion lT) T3 z 0 1 (by simp) (by decide)
  simp only [zero_mul,one_mul,neg_mul,zero_add,add_zero] at h g
  funext i
  fin_cases i
  · exact h.1
  · exact h.2
  · exact g

theorem bareU_spin (z : ℂ) : bareU (spin z) = U 1 (bareU z) := by
  have h := Angular.pair (expansion lU) U01 z turn1 (by decide)
  have g := Angular.pair (expansion lU) U23 z turn3 (by decide)
  funext i
  fin_cases i
  · exact h.1
  · exact h.2
  · exact g.1
  · exact g.2

theorem bareE_spin (z : ℂ) : bareE (spin z) = E 1 (bareE z) := by
  have h := Angular.real (expansion lE) E1 z 0 1 (by simp) (by decide)
  have g := Angular.real (expansion lE) E2 z 4 (-1) (by simp [phase_four]) (by decide)
  simp only [one_mul,neg_mul] at h g
  funext i
  fin_cases i
  · exact h
  · exact g

#print axioms bareT_star
#print axioms bareU_star
#print axioms bareE_star
#print axioms bareT_spin
#print axioms bareU_spin
#print axioms bareE_spin
end
end Bolza.Quasi.Mirrors
