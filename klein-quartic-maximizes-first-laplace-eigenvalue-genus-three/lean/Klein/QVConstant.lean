import QVLocal
import QVBounds

/-! The coefficients have sublinear growth at all three punctures.
The seventh tends to zero at infinity and is consequently zero. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open Finset
namespace CyclicCover

variable (H : Triple → ℂ) (s : ConeSection Cone 2 H) (C : ℝ) (b : Bounded H C)
  (w : ℂ) (hw : w^7=1) (ne : w ≠ 1)
include s hw ne b

theorem constant (j : Fin 7) (u : ℂ) (a : u ≠ 0) (d : u+1 ≠ 0) :
    coefficient H w j u = coefficient H w j 1 :=
  sublinear _ ((7*C)^7*65536) (analytic H s w hw ne j)
    (fun _ e f => bound_moment H C b w hw j (sheet e f)) u a d

theorem absent : coefficient H w 6 1 = 0 := by
  by_contra h
  let D := (7*C)^7*65536
  let F := ‖coefficient H w 6 1‖^7
  have hf : 0 < F := pow_pos (norm_pos_iff.mpr h) _
  let t := max 2 (D / F + 1)
  have l : 2 ≤ t := le_max_left _ _
  have lt : 0 < t := by linarith
  have gt : D / F < t := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have a : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr lt.ne'
  have d : (t:ℂ)+1 ≠ 0 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have z : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos lt]
  have e : ‖(t:ℂ)‖ * ‖coefficient H w 6 (t:ℂ)‖^7 ≤ D :=
    bound_last H C b w hw (sheet a d) (by rw [z]; exact l)
  rw [constant H s C b w hw ne 6 _ a d,z] at e
  exact (not_lt_of_ge e) ((div_lt_iff₀ hf).mp gt)

end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
