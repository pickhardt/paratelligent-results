import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! # Geodesics and lines on the hyperboloid
A line is given by a unit spacelike normal. A geodesic segment that
starts on one line and ends on another is at least as long as the
distance between the lines. No topology is used. -/
namespace Klein.Hex
open Real
noncomputable section

abbrev Sp := ℝ × ℝ × ℝ
def lo (u v : Sp) : ℝ := u.1*v.1 - (u.2.1*v.2.1 + u.2.2*v.2.2)
def vol (u v w : Sp) : ℝ := u.1*(v.2.1*w.2.2-v.2.2*w.2.1) -
  u.2.1*(v.1*w.2.2-v.2.2*w.1) + u.2.2*(v.1*w.2.1-v.2.1*w.1)

theorem lo_comm (u v : Sp) : lo u v = lo v u := by unfold lo; ring

theorem vol_mul (u v w x y z : Sp) : vol u v w * vol x y z =
    lo u x*(lo v y*lo w z-lo v z*lo w y) - lo u y*(lo v x*lo w z-lo v z*lo w x) +
    lo u z*(lo v x*lo w y-lo v y*lo w x) := by unfold vol lo; ring

/-- The distance between two points on two lines bounds the product of
the normals. -/
theorem separated {x y n m : Sp} (xx : lo x x = 1) (yy : lo y y = 1)
    (nn : lo n n = -1) (mm : lo m m = -1) (xn : lo x n = 0) (ym : lo y m = 0) :
    (lo n m)^2 ≤ (lo x y)^2 := by
  have A := vol_mul x y n x y n
  have B := vol_mul x n m x n m
  have K := vol_mul x y n x n m
  rw [lo_comm y x,lo_comm n x,lo_comm n y] at A
  rw [lo_comm n x,lo_comm m x,lo_comm m n] at B
  rw [lo_comm y x,lo_comm n x] at K
  simp only [xx,yy,nn,mm,xn,ym] at A B K
  set c := lo x y
  set α := lo y n
  set μ := lo n m
  set ν := lo x m
  set p := vol x y n
  set q := vol x n m
  have a : p^2 = c^2 - 1 - α^2 := by linear_combination A
  have b : q^2 = ν^2 + 1 - μ^2 := by linear_combination B
  have k : p*q = c*ν - α*μ ∨ p*q = α*μ - c*ν := by
    exact Or.inr (by linear_combination K)
  have k2 : p^2*q^2 = (c*ν-α*μ)^2 := by
    rw [←mul_pow]
    rcases k with k|k
    · rw [k]
    · rw [k]; ring
  rw [a,b] at k2
  have ha : 0 ≤ c^2-1-α^2 := a ▸ sq_nonneg p
  have hb : 0 ≤ ν^2+1-μ^2 := b ▸ sq_nonneg q
  rcases ha.eq_or_lt with z|z
  · rw [←z,zero_mul] at k2
    have e : c*ν = α*μ := by
      have := pow_eq_zero_iff (two_ne_zero) |>.mp k2.symm
      linarith only [this]
    have cc : c^2 = 1+α^2 := by linarith only [z]
    have h : c^2*(ν^2+1-μ^2) = c^2 - μ^2 := by
      have e2 : c^2*ν^2 = α^2*μ^2 := by rw [←mul_pow,e,mul_pow]
      linear_combination e2 - μ^2*cc
    have := mul_nonneg (sq_nonneg c) hb
    linarith only [h,this]
  · have h : 0 ≤ (c^2-1-α^2)*(1+α^2-μ^2) := by
      have e : (c^2-1-α^2)*(1+α^2-μ^2) = (ν*(1+α^2)-c*α*μ)^2 := by
        linear_combination (1+α^2)*k2
      rw [e]; positivity
    have := nonneg_of_mul_nonneg_right h z
    linarith only [z,this]

/-- A unit speed geodesic. -/
def go (x w : Sp) (t : ℝ) : Sp :=
  (cosh t*x.1+sinh t*w.1,cosh t*x.2.1+sinh t*w.2.1,cosh t*x.2.2+sinh t*w.2.2)

theorem lo_go (n x w : Sp) (t : ℝ) : lo n (go x w t) = cosh t*lo n x + sinh t*lo n w := by
  unfold lo go; ring

structure Track (x w : Sp) : Prop where
  point : lo x x = 1
  speed : lo w w = -1
  tangent : lo x w = 0

variable {x w n m : Sp}

theorem Track.gram (h : Track x w) (s t : ℝ) : lo (go x w s) (go x w t) = cosh (t-s) := by
  have e : lo (go x w s) (go x w t) = cosh s*cosh t*lo x x +
    (cosh s*sinh t+sinh s*cosh t)*lo x w + sinh s*sinh t*lo w w := by unfold lo go; ring
  rw [e,h.point,h.speed,h.tangent,cosh_sub]; ring

theorem Track.unit (h : Track x w) (t : ℝ) : lo (go x w t) (go x w t) = 1 := by
  rw [h.gram,sub_self,cosh_zero]

/-- Time needed to pass from one line to another. -/
theorem Track.gap (h : Track x w) (nn : lo n n = -1) (mm : lo m m = -1) {s t : ℝ}
    (a : lo n (go x w s) = 0) (b : lo m (go x w t) = 0) :
    |lo n m| ≤ cosh (t-s) := by
  have e := separated (h.unit s) (h.unit t) nn mm (by rwa [lo_comm]) (by rwa [lo_comm])
  rw [h.gram] at e
  exact abs_le_of_sq_le_sq e (cosh_pos _).le

theorem three (n x w : Sp) (r s t : ℝ) : sinh (t-r)*lo n (go x w s) =
    sinh (t-s)*lo n (go x w r) + sinh (s-r)*lo n (go x w t) := by
  simp only [lo_go,sinh_sub]
  ring

#print axioms Track.gap
end
end Klein.Hex
