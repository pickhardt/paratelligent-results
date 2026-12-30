import BAngle
import AFrames
/-! Normalization of Lorentz data for a periodic boundary. -/
namespace Klein.Primitive.Lifted.Darts.Strip
open Real Project Half
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

open Pants.Weave.Paving

def orientVec (side : Bool) (u : V) : V := (u.1,if side then -u.2 else u.2)

theorem sign_dot (b : Bool) (u v : V) : dot (orientVec b u) (orientVec b v) = dot u v := by
  cases b <;> simp [orientVec,dot]

theorem sign_det (b : Bool) (u v : V) (h : decide (det u v < 0) = b) :
    0 ≤ det (orientVec b u) (orientVec b v) := by
  cases b
  · simpa [orientVec,det] using (show 0 ≤ det u v by simpa using h)
  · have d := of_decide_eq_true h
    simp only [orientVec,if_true,det] at *
    linarith

theorem signed_unit {u : V} (g : unit u) (b d : Bool) : unit (orientVec b (reverseDir u d)) := by
  rw [unit,sign_dot]
  cases d <;> simpa [unit,reverseDir,dot] using g

theorem cos_angle {u v : V} (g : unit u) (h : unit v) : cos (arccos (dot u v)) = dot u v := by
  have e : (dot u v)^2 + (det u v)^2 = dot u u * dot v v := by unfold dot det;ring
  rw [show dot u u = 1 from g,show dot v v = 1 from h] at e
  apply cos_arccos <;> nlinarith [sq_nonneg (det u v)]

theorem translated_det (h : ℝ) (p u v : Space) :
    det3 (translate h p) (translate h u) (translate h v) = det3 p u v := by
  simp only [det3,det,translate]
  have a := cosh_sq_sub_sinh_sq h
  have z := congrArg (fun r : ℝ => det3 p u v * r) a
  simp only [det3,det] at z
  linarith only [z] -- * cosh_sq_sub_sinh_sq h

variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ} (m : Marks a i j k) (side : Bool)

def enter (x : Arc) := orientVec side (reverseDir (m.crossing x.1).enter (m.backwards x))
def leave (x : Arc) := orientVec side
  (reverseDir (m.crossing x.1).leave (m.backwards (m.after side x)))

theorem entered (x : Arc) : unit (enter m side x) :=
  signed_unit (m.crossing _).first _ _

theorem leftward (x : Arc) : unit (leave m side x) :=
  signed_unit (m.crossing _).second _ _

theorem handed (x : Arc) : 0 ≤ det (enter m side x) (leave m side x) :=
  sign_det _ _ _ (m.jump side x)

theorem realized (x : Arc) :
    cos (m.rotation side x) = dot (enter m side x) (leave m side x) := by
  rw [show m.rotation side x = arccos (dot (enter m side x) (leave m side x))
    by rw [enter,leave,sign_dot];rfl]
  exact cos_angle (entered _ _ _) (leftward _ _ _)

#print axioms realized

end
end Klein.Primitive.Lifted.Darts.Strip

