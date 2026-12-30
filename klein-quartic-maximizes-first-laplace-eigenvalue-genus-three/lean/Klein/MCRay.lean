import MCCircuit

/-! # The projective line through a concurrent crossing -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def direction (u v w : V) : V := (det w v,-det w u)
theorem plane_direction (u v w : V) (t : ℝ) :
    Cycles.axes u v (t*(direction u v w).1) (t*(direction u v w).2) =
    (t*det u v) • w := by
  ext <;> simp [Cycles.axes,direction,det] <;> ring

theorem radial {w : V} (speed : unit w) (t : ℝ)
    (ok : upper (Cycles.liftPoint (t • w))) :
    ∃ s, Cycles.liftPoint (t • w) = ray s w := by
  let p := Cycles.liftPoint (t • w)
  have h : p.1 * p.1 - (p.1*t)^2 = 1 := by
    have u : p.1 * p.1 - dot p.2 p.2 = 1 := ok.1
    have g : p.2 = (p.1*t) • w := by
      ext <;> simp [p,Cycles.liftPoint] <;> ring
    rw [g] at u
    simp [dot] at u
    unfold unit dot at speed
    linear_combination u + (p.1*t)^2 * speed
  have e : 0 < p.1 + p.1*t := by
    have x : 0 < p.1 := ok.2
    nlinarith only [x,h,sq_nonneg (p.1+p.1*t)]
  have d : (p.1 + p.1*t)⁻¹ = p.1 - p.1*t := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith
  have s : sinh (log (p.1+p.1*t)) = p.1*t := by
    rw [sinh_eq,exp_neg,exp_log e,d]
    ring
  have c : cosh (log (p.1+p.1*t)) = p.1 := by
    rw [cosh_eq,exp_neg,exp_log e,d]
    ring
  refine ⟨log (p.1+p.1*t),?_⟩
  rw [ray,s,c]
  apply Prod.ext
  · rfl
  · ext <;> simp [p,Cycles.liftPoint] <;> ring

def firstTransport {u v : V} (h : det u v ≠ 0) (w : V) :
    Transport w u (direction u v w) (1,0) where
  first := (u.1,v.1)
  second := (u.2,v.2)
  m := det u v
  n := 1
  along := by ext <;> simp [action,direction,det] <;> ring
  axis := by simp [action]
  parity := by simpa [det,mul_comm,pow_two] using sq_pos_of_ne_zero h

def secondTransport {u v : V} (h : det u v ≠ 0) (w : V) :
    Transport w v (direction u v w) (0,1) where
  first := (u.1,v.1)
  second := (u.2,v.2)
  m := det u v
  n := 1
  along := by ext <;> simp [action,direction,det] <;> ring
  axis := by simp [action]
  parity := by simpa [det,mul_comm,pow_two] using sq_pos_of_ne_zero h
#print axioms radial

end Darts
end
end Klein.Primitive.Lifted
