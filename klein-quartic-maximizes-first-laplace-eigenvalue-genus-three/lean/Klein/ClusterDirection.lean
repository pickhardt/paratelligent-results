import Cluster
import Mathlib.Algebra.QuadraticDiscriminant

namespace Klein
set_option maxHeartbeats 2400000

/-- A symmetric three by three odd crossing matrix, specified by entries
12, 13, 23. The diagonal vanishes by alternation. -/
structure OddMoment (h : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  pa : 0 ≤ a
  pb : 0 ≤ b
  pc : 0 ≤ c
  total : 2 * (a + b + c) = 6*h

namespace OddMoment
variable {h : ℝ}

noncomputable def form (M : OddMoment h) (x y z : ℝ) :=
  2 * (M.a*x*y + M.b*x*z + M.c*y*z)

/-- Row sums dotted with the indicated vector. -/
noncomputable def rows (M : OddMoment h) (u v w : ℝ) :=
  (M.a + M.b)*u + (M.a + M.c)*v + (M.b + M.c)*w

/-- The positive-spectrum moment with density x-1. Each of the three
diagonal densities has mean one, so removing the constant atom introduces
the square of the sum. -/
noncomputable def energy (M : OddMoment h) (x y z : ℝ) :=
  (x+y+z)^2 - M.form x y z

theorem rowIdentity (M : OddMoment h) {x y z : ℝ} (tr : x+y+z = 0)
    (unit : x^2+y^2+z^2 = 1) :
    M.form x y z = M.rows (1/2-2*x^2) (1/2-2*y^2) (1/2-2*z^2) := by
  have xy : 2*x*y = 1-2*x^2-2*y^2 := by
    rw [show z = -(x+y) by linarith] at unit
    linarith
  have xz : 2*x*z = 1-2*x^2-2*z^2 := by
    rw [show y = -(x+z) by linarith] at unit
    linarith
  have yz : 2*y*z = 1-2*y^2-2*z^2 := by
    rw [show x = -(y+z) by linarith] at unit
    linarith
  unfold form rows
  linarith only [congrArg (fun t => M.a*t) xy,congrArg (fun t => M.b*t) xz,
    congrArg (fun t => M.c*t) yz]

theorem centered (M : OddMoment h) {x y z : ℝ} (tr : x+y+z = 0)
    (unit : x^2+y^2+z^2 = 1) :
    M.energy x y z = h + 2 * M.rows (x^2-1/3) (y^2-1/3) (z^2-1/3) := by
  rw [energy,tr,M.rowIdentity tr unit]
  unfold rows
  linarith only [M.total]

theorem alongScalar (M : OddMoment h) {u v w : ℝ} (tr : u+v+w = 0) (s : ℝ) :
    M.energy (u+s/3) (v+s/3) (w+s/3) =
      (1-2*h/3)*(s*s) - 2*M.rows u v w*s/3 + M.energy u v w := by
  unfold energy form rows
  rw [show w = -(u+v) by linarith]
  linarith only [congrArg (fun x => s^2*x) M.total]

theorem lower (M : OddMoment h) {x y z : ℝ} (unit : x^2+y^2+z^2 = 1) :
    -3*h ≤ M.form x y z := by
  have xy : -1 ≤ 2*x*y := by linarith [sq_nonneg (x+y),sq_nonneg z]
  have xz : -1 ≤ 2*x*z := by linarith [sq_nonneg (x+z),sq_nonneg y]
  have yz : -1 ≤ 2*y*z := by linarith [sq_nonneg (y+z),sq_nonneg x]
  unfold form
  linarith only [M.total,mul_le_mul_of_nonneg_left xy M.pa,
    mul_le_mul_of_nonneg_left xz M.pb,mul_le_mul_of_nonneg_left yz M.pc]
end OddMoment

/-- Data in an eigenbasis of a unit traceless Hermitian direction.
The maximum m is expressed homogeneously on the trace-zero plane.
The second quadratic inequality comes from positive spectral weights. -/
structure Direction (h1 h3 m : ℝ) where
  x : ℝ
  y : ℝ
  z : ℝ
  trace : x+y+z = 0
  unit : x^2+y^2+z^2 = 1
  first : OddMoment h1
  third : OddMoment h3
  D : ℝ
  cubic : ℝ
  linear : D = first.energy x y z
  degree3 : cubic = third.form x y z
  maximum : ∀ u v w, u+v+w = 0 → first.energy u v w ≤ m*(u^2+v^2+w^2)
  spectral : ∀ u v w, 0 ≤ first.energy u v w

namespace Direction
variable {h1 h3 m d : ℝ}

theorem D_bounds (v : Direction h1 h3 m) : 0 ≤ v.D ∧ v.D ≤ m := by
  have h := v.maximum _ _ _ v.trace
  rw [v.unit,mul_one] at h
  rw [v.linear]
  exact ⟨v.spectral _ _ _,h⟩

theorem mpos (v : Direction h1 h3 m) : 0 ≤ m := v.D_bounds.1.trans v.D_bounds.2

theorem h1upper (v : Direction h1 h3 m) : h1 ≤ 1.5 := by
  have h := v.spectral 1 1 1
  unfold OddMoment.energy OddMoment.form at h
  linarith only [h,v.first.total]

theorem h3nonneg (v : Direction h1 h3 m) : 0 ≤ h3 := by
  linarith only [v.third.total,v.third.pa,v.third.pb,v.third.pc]

theorem centeredNorm {x y z : ℝ} (tr : x+y+z = 0) (unit : x^2+y^2+z^2 = 1) :
    (x^2-1/3)^2 + (y^2-1/3)^2 + (z^2-1/3)^2 = 1/6 := by
  have quartic : x^4 + y^4 + z^4 = (x^2+y^2+z^2)^2 / 2 := by
    rw [show z = -(x+y) by linarith]
    ring
  rw [unit] at quartic
  linarith only [unit,quartic]

/-- Restrict the positive quadratic form to the line Z + s I/3.
Its discriminant controls both signs of the correction, also when the
scalar direction has zero energy. -/
theorem correction (v : Direction h1 h3 m) (hm : 0 ≤ m) :
    (v.D-h1)^2 ≤ 6*(1-2*h1/3)*m := by
  let u := v.x^2-1/3
  let w := v.y^2-1/3
  let z := v.z^2-1/3
  have tr : u+w+z = 0 := by unfold u w z; linarith only [v.unit]
  have norm : u^2+w^2+z^2 = 1/6 := centeredNorm v.trace v.unit
  have mx := (v.maximum u w z tr).trans (mul_le_mul_of_nonneg_left norm.le hm)
  have rwD : v.D = h1 + 2 * v.first.rows u w z :=
    v.linear.trans (v.first.centered v.trace v.unit)
  have test (s : ℝ) : 0 ≤ (1-2*h1/3)*(s*s) + ((h1-v.D)/3)*s + m/6 := by
    have p := v.spectral (u+s/3) (w+s/3) (z+s/3)
    rw [v.first.alongScalar tr] at p
    rw [rwD]
    linarith only [p,mx]
  have h := discrim_le_zero test
  unfold discrim at h
  linarith only [h]

theorem bounds (v : Direction h1 h3 m) (hm : 0 ≤ m) (hd : 0 ≤ d)
    (hsq : d^2 = 6*(1-2*h1/3)*m) :
    v.D ≤ h1+d ∧ h1-d-9*h3/4 ≤ v.D + 3/4*v.cubic := by
  have c := v.correction hm
  rw [← hsq] at c
  obtain ⟨l,u⟩ := abs_le.mp ((sq_le_sq.mp c).trans_eq (abs_of_nonneg hd))
  have third := v.third.lower v.unit
  rw [← v.degree3] at third
  constructor <;> linarith only [l,u,third]

theorem maxBound (v : Direction h1 h3 m) (attained : v.D = m) (hd : 0 ≤ d)
    (hsq : d^2 = 6*(1-2*h1/3)*m) : m ≤ h1+d :=
  attained.ge.trans (v.bounds v.mpos hd hsq).1

#print axioms h1upper
#print axioms maxBound
#print axioms bounds
end Direction
end Klein
