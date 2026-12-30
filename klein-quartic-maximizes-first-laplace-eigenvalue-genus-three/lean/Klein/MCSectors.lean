import MCTransition
/-! # Interior angles and the turns of the opposed boundary walks -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Marks
variable (m : Marks a i j k)

/-- The measured turn of the geodesic carried by an incoming arc and
the outgoing arc on its chosen side. -/
def rotation (d : Bool) (x : Arc) :=
  (m.crossing x.1).turn (m.backwards x) (m.backwards (m.after d x))
def rotations (d : Bool) (w : List Arc) := (w.map (m.rotation d)).sum
def angle (t : Fin 3) := π - (m.crossing t).turn false (e m.raw t ^^ m.faceDir)

theorem nonnegative (t : Fin 3) : 0 ≤ m.angle t :=
  sub_nonneg.mpr ((m.crossing t).bounds _ _).2

theorem oriented (d : Bool) (x : Arc) :
    m.rotation d x = (m.crossing x.1).turn false (e m.raw x.1 ^^ d) := by
  rw [rotation,m.order]
  simpa using (m.crossing x.1).independent false (e m.raw x.1 ^^ d) (m.backwards x)

theorem rotations_short (x : Arc) : m.rotation m.faceDir x = π - m.angle x.1 := by
  rw [m.oriented,angle,sub_sub_cancel]

theorem rotations_long (x : Arc) : m.rotation (!m.faceDir) x = m.angle x.1 := by
  rw [m.oriented,show (e m.raw x.1 ^^ (!m.faceDir)) = !(e m.raw x.1 ^^ m.faceDir)
    by cases m.faceDir <;> simp,Cross.opposite]
  rfl

#print axioms rotations_long
end Marks

end Darts
end
end Klein.Primitive.Lifted
