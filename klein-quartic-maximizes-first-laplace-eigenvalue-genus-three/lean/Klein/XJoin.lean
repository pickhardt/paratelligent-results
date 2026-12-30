import XVertex
import WAcross

/-! # Closure of the circuit on the Klein curve
Each factor of the Coxeter rotation is an actual chart transition
fixing the vertex. Thus the endpoints in successive labelled chambers
represent a single point of the disk quotient. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz DeckFrame

theorem end_in (s : Wall) (u : Bool) : ‖pt s (endY u)‖ < 1 :=
  (Atlas.radius s _ (by cases u <;> simp [endY])).trans_lt (by norm_num)

theorem spin_related (s : Wall) (u : Bool) (i : Face) (k : ℕ) :
    Related gamma (place i (pt s (endY u)))
      (place (spinFace s (incident s u) i k) (pt s (endY u))) := by
  have hz := end_in s u
  have fixed (j : Face) (t : Wall) (h : Glass.change t (pt s (endY u)) = pt s (endY u)) :
      Related gamma (place j (pt s (endY u))) (place (reflect false t j) (pt s (endY u))) := by
    have a := Broken.adjacent j t hz
    rw [h] at a
    exact orbit_symm (place_in _ hz) a
  have p := (Glass.transport s (endY u) false).1
  have q := (Glass.transport (incident s u) (endY (incidentEnd s u)) false).1
  rw [incident_endpoint] at q
  induction k with
  | zero => exact orbit_refl _
  | succ k ih =>
    rw [spinFace]
    exact orbit_trans (place_in _ hz) ih
      (orbit_trans (place_in _ hz) (fixed _ _ q) (fixed _ _ p))

def pathLift (n : ℕ) (y : ℝ) := place (pathFace n) (pt (pathWall n) y)

theorem path_related (n : ℕ) (h : n < 18) :
    Related gamma (pathLift n (Glass.turn (backwards n)))
      (pathLift (n+1) (-Glass.turn (backwards (n+1)))) := by
  have e (u : Bool) : Glass.turn u = endY (!u) := by cases u <;> rfl
  rw [pathLift,pathLift,← path_join n h,path_face_step n h,e]
  exact spin_related (pathWall n) (!backwards n) (pathFace n) (exitOrder n / 2)

theorem path_inside (n : ℕ) (y : ℝ) (hy : |y| ≤ 1) : ‖pathLift n y‖ < 1 :=
  place_in _ ((Atlas.radius _ _ hy).trans_lt (by norm_num))

def pathOn (u : UpperUniformization) (n : ℕ) (y : ℝ) :=
  u.p (upperPoint (pathLift n y))

theorem path_connected (u : UpperUniformization) (n : ℕ) (h : n < 18) :
    pathOn u n (Glass.turn (backwards n)) =
      pathOn u (n+1) (-Glass.turn (backwards (n+1))) := by
  have m (v : Bool) : |Glass.turn v| ≤ 1 := by cases v <;> simp [Glass.turn]
  exact (u.data.exact_fibers (path_inside n _ (m _))
    (path_inside (n+1) _ (by rw [abs_neg]; exact m _))).mpr (path_related n h)

theorem path_closed (u : UpperUniformization) :
    pathOn u 17 (Glass.turn (backwards 17)) = pathOn u 0 (-Glass.turn (backwards 0)) :=
  path_connected u 17 (by decide)

#print axioms path_related
#print axioms path_connected
#print axioms path_closed

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

