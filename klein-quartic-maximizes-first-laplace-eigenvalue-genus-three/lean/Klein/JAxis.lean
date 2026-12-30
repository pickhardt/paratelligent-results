import HTorus

/-! # Two axes on the hyperboloid

Place their crossing at the origin. In the spin representation
the two boosts have generators diag(1,-1) and [[-u,v],[v,u]].
The SL₂ product records the other primitive length. We use the
spatial plane to calculate the area density in the two signed
normal coordinates. -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 35000

namespace Axis

structure Matrix2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def mul (x y : Matrix2) : Matrix2 :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def tr (x : Matrix2) := x.a + x.d
def boost (t u v : ℝ) : Matrix2 :=
  ⟨cosh t+u*sinh t,v*sinh t,v*sinh t,cosh t-u*sinh t⟩

structure Crossing (a b c : ℝ) where
  u : ℝ
  v : ℝ
  unit : u^2+v^2 = 1
  orientation : 0 < v
  word : tr (mul (boost b 1 0) (boost c (-u) v)) = 2*cosh a

def dist (i : ℕ) (s : ℝ) := (i+s)/6

variable {a b c : ℝ} (k : Crossing a b c)

theorem Crossing.angle_eq (hb : 0 < b) (hc : 0 < c) : k.u = angle a b c := by
  rw [angle,eq_div_iff (mul_pos (sinh_pos_iff.mpr hb) (sinh_pos_iff.mpr hc)).ne']
  have h := k.word
  unfold tr mul boost at h
  dsimp only at h
  linarith only [h]

/-- First quadrant representative and the opposite pair. -/
def spatial (x y : ℝ) : ℝ × ℝ := (x, (y-k.u*x)/k.v)

theorem recover (x y : ℝ) :
    (spatial k x y).1 = x ∧ k.u*(spatial k x y).1 + k.v*(spatial k x y).2 = y := by
  refine ⟨rfl,?_⟩
  simp only [spatial,mul_div_cancel₀ _ k.orientation.ne']
  ring

def time (p : ℝ × ℝ) := √(1+p.1^2+p.2^2)
def jac (e : ℝ) :=
  |(spatial k (1/6) 0).1*(spatial k 0 (e/6)).2 -
    (spatial k 0 (e/6)).1*(spatial k (1/6) 0).2|
def price (i j : ℕ) (b : Bool) (p : ℝ × ℝ) :=
  jac k (-(sign b:ℝ)) / time (spatial k (dist i p.1) (-(sign b:ℝ) * dist j p.2))

theorem jac_eq (b : Bool) : jac k (-(sign b:ℝ)) = 1/(36*k.v) := by
  have h := k.orientation
  unfold jac spatial
  cases b <;> norm_num [sign,abs_div,abs_mul,abs_of_pos h] <;> field_simp <;> ring

theorem price_eq (i j : ℕ) (flip : Bool) (p : ℝ × ℝ) (hb : 0 < b) (hc : 0 < c) :
    price k i j flip p = (1/√(rad i j (sign flip) (angle a b c) p))/36 := by
  let x := dist i p.1
  let y := dist j p.2
  let e : ℝ := sign flip
  have h := k.orientation
  have sqe : e^2 = 1 := by cases flip <;> norm_num [e,sign]
  have step : k.v * time (spatial k x (-e*y)) = √(rad i j (sign flip) (angle a b c) p) := by
    rw [← k.angle_eq hb hc,time,← Real.sqrt_sq h.le,← Real.sqrt_mul (sq_nonneg k.v)]
    congr 1
    simp only [spatial]
    have d : rad i j (sign flip) k.u p = 1-k.u^2+x^2+y^2+2*e*k.u*x*y := by
      unfold rad x y e dist
      ring
    rw [d]
    field_simp
    linarith only [k.unit,congrArg (fun z => z*x^2) k.unit,congrArg (fun z => z*y^2) sqe]
  rw [price,jac_eq,← step]
  change 1/(36*k.v) / time (spatial k x (-e*y)) = _
  ring

#print axioms price_eq
end Axis
end
end Klein.Spline
