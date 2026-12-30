import NextMatrix
import NextSystole
import NextMark
import TwentyDescentModel

/-! # Realization on the quotient set

The projection has exactly the matrix orbits as its fibers. Both the
lower bound and its equality witness hold here before introducing
analysis on the compact quotient. -/
namespace Bolza.Quasi.Mirrors.AxialSurface
open Oct
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000

theorem octagon : Octagon projection := ordinary_iff.mpr model

theorem matrix_orbits : Presentation projection := presentation_iff.mpr octagon

theorem minimal :
    IsLeast {r : ℝ | ∃ z w : ℂ, ‖z‖ < 1 ∧ ‖w‖ < 1 ∧ z ≠ w ∧
      projection z = projection w ∧ r = PeriodDisk.coshDist z w}
      (2*(1+root)^2-1) := by
  constructor
  · have hz : ‖(0:ℂ)‖ < 1 := by norm_num
    have hw := move_small 0 hz
    have same := (octagon _ _ hw hz).mpr (.rel _ _ ⟨0,hz,rfl⟩)
    have ne : move 0 0 ≠ 0 := by
      intro eq
      have b := axis_distance
      rw [eq] at b
      norm_num [PeriodDisk.coshDist] at b
      have k : 0 < root := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    exact ⟨_,_,hw,hz,ne,same,axis_distance.symm⟩
  · rintro _ ⟨z,w,hz,hw,ne,eq,rfl⟩
    exact octagon.lower z w hz hw ne eq

theorem matrix_iff {X : Type} {f : ℂ → X} :
    (Presentation f ∧ ∀ x, ∃ z : ℂ, ‖z‖ < 1 ∧ f z = x) ↔
    ∃ e : AxialSurface ≃ X, ∀ z : OpenDisk, e (mk z) = f z.val := by
  rw [presentation_iff,ordinary_iff,identification_iff]

#print axioms matrix_orbits
#print axioms minimal
#print axioms matrix_iff
end Bolza.Quasi.Mirrors.AxialSurface
