import NPose
import RIntegral

/-! # The three real places of `ℤ[η]`
The norm form of the order is definite at two of the three places. So an integer
quaternion of norm one has bounded conjugates, and a bound at the first place leaves
finitely many. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- The value of `x + yη + zη²` with `η` replaced by another root. -/
def Int3.at (e : ℝ) (a : Int3) : ℝ := a.x+a.y*e+a.z*e^2
def Root (e : ℝ) : Prop := e^3 = 1+2*e-e^2

theorem at_eta (a : Int3) : a.at eta = a.real := rfl
theorem root_eta : Root eta := Int3.root
theorem at_add (e : ℝ) (a b : Int3) : (a+b).at e = a.at e+b.at e := by
  change (Int3.add a b).at e = _; simp only [Int3.at,Int3.add]; push_cast; ring
theorem at_neg (e : ℝ) (a : Int3) : (-a).at e = -a.at e := by
  change (Int3.neg a).at e = _; simp only [Int3.at,Int3.neg]; push_cast; ring
theorem at_mul {e : ℝ} (h : Root e) (a b : Int3) : (a*b).at e = a.at e*b.at e := by
  change (Int3.mul a b).at e = _
  have h : e^3 = 1+2*e-e^2 := h
  simp only [Int3.at,Int3.mul]; push_cast
  linear_combination -((a.y*b.z+a.z*b.y)+(a.z*b.z)*(e-1))*h

/-- The other two roots. -/
theorem conjugates : ∃ u v : ℝ, Root u ∧ Root v ∧ (-0.4451 < u ∧ u < -0.445) ∧ -1.802 < v ∧ v < -1.8019 := by
  obtain ⟨e,u,v,-,hu,hv,-,u0,u1,v1⟩ := cubic_roots
  unfold cubic at hu hv
  have hu : u^3 = 1+2*u-u^2 := by linarith
  have hv : v^3 = 1+2*v-v^2 := by linarith
  refine ⟨u,v,hu,hv,⟨?_,?_⟩,?_,?_⟩
  · by_contra h
    have h := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u0.le),mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u0.le)) (by linarith : 0 ≤ -u)]
  · by_contra h
    have h := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u1.le),mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u1.le)) (by linarith : 0 ≤ u+1)]
  · by_contra h
    have h := not_lt.mp h
    nlinarith [sq_nonneg (v+1.802),mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (v+1.802))]
  · by_contra h
    have h := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr v1.le),mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr v1.le)) (by linarith : 0 ≤ -v)]

/-- The coordinates from the conjugates. -/
theorem coordinate_box {u v : ℝ} (hu : -0.4451 < u ∧ u < -0.445) (hv : -1.802 < v ∧ v < -1.8019) {a : Int3} {A B : ℝ}
    (h1 : |a.at eta| ≤ A) (h2 : |a.at u| ≤ B) (h3 : |a.at v| ≤ B) :
    |(a.x:ℝ)| ≤ 0.25*A+2.6*B ∧ |(a.y:ℝ)| ≤ 0.45*A+3.1*B ∧ |(a.z:ℝ)| ≤ 0.2*A+0.7*B := by
  obtain ⟨l,m⟩ := eta_bounds
  norm_num at l m
  obtain ⟨u0,u1⟩ := hu; obtain ⟨v0,v1⟩ := hv
  simp only [Int3.at] at h1 h2 h3
  generalize (a.x:ℝ) = x at *; generalize (a.y:ℝ) = y at *; generalize (a.z:ℝ) = z at *
  have A0 := (abs_nonneg _).trans h1
  have B0 := (abs_nonneg _).trans h2
  have q (p : ℝ) (c C : ℝ) (hc : 0 < c) (h : |p*c| ≤ C) : |p| ≤ C/c := by
    rw [abs_mul,abs_of_pos hc] at h; exact (le_div_iff₀ hc).mpr h
  have s : |y+z*(eta+u)| ≤ (A+B)/1.69 := by
    refine (q _ (eta-u) (A+B) (by linarith) ?_).trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
    rw [show (y+z*(eta+u))*(eta-u) = (x+y*eta+z*eta^2)-(x+y*u+z*u^2) by ring]
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have r : |y+z*(u+v)| ≤ 2*B/1.35 := by
    refine (q _ (u-v) (2*B) (by linarith) ?_).trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith))
    rw [show (y+z*(u+v))*(u-v) = (x+y*u+z*u^2)-(x+y*v+z*v^2) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hz : |z| ≤ ((A+B)/1.69+2*B/1.35)/3.04 := by
    refine (q _ (eta-v) _ (by linarith) ?_).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    rw [show z*(eta-v) = (y+z*(eta+u))-(y+z*(u+v)) by ring]
    exact (abs_sub _ _).trans (add_le_add s r)
  have z1 : |z| ≤ 0.2*A+0.7*B := hz.trans (by norm_num; linarith)
  have hy : |y| ≤ 2*B/1.35+2.2471*|z| := by
    rw [show y = (y+z*(u+v))-z*(u+v) by ring]
    refine (abs_sub _ _).trans (add_le_add r ?_)
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
  have y1 : |y| ≤ 0.45*A+3.1*B := hy.trans (by norm_num at *; linarith)
  refine ⟨?_,y1,z1⟩
  have hx : |x| ≤ B+0.4451*|y|+0.2*|z| := by
    rw [show x = (x+y*u+z*u^2)-y*u-z*u^2 by ring]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h2 ?_)) ?_)
    · rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _)
    · rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) (abs_nonneg _)
  exact hx.trans (by norm_num at *; linarith)

/-- Finitely many integers have all three values bounded. -/
theorem finite_box {u v : ℝ} (hu : -0.4451 < u ∧ u < -0.445) (hv : -1.802 < v ∧ v < -1.8019) (A B : ℝ) :
    {a : Int3 | |a.at eta| ≤ A ∧ |a.at u| ≤ B ∧ |a.at v| ≤ B}.Finite := by
  let N : ℤ := ⌈0.45*|A|+3.1*|B|⌉
  have k (n : ℤ) (h : |(n:ℝ)| ≤ 0.45*|A|+3.1*|B|) : n ∈ Set.Icc (-N) N := by
    have := h.trans (Int.le_ceil _)
    rw [abs_le] at this
    exact ⟨by exact_mod_cast this.1,by exact_mod_cast this.2⟩
  refine Set.Finite.of_finite_image (f := fun a => (a.x,a.y,a.z)) (((Set.finite_Icc (-N) N).prod
    ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N))).subset ?_) ?_
  · rintro _ ⟨a,⟨h1,h2,h3⟩,rfl⟩
    obtain ⟨x,y,z⟩ := coordinate_box hu hv h1 h2 h3
    have A1 := le_abs_self A; have B1 := le_abs_self B
    have A0 := abs_nonneg A; have B0 := abs_nonneg B
    exact ⟨k _ (by linarith),k _ (by linarith),k _ (by linarith)⟩
  · rintro ⟨x,y,z⟩ - ⟨x',y',z'⟩ - h
    simp only [Prod.mk.injEq] at h; obtain ⟨rfl,rfl,rfl⟩ := h; rfl

namespace Quat
theorem nrd_at {e : ℝ} (h : Root e) (p : Quat) : p.nrd.at e = p.a.at e^2+p.b.at e^2+p.c.at e^2+p.d.at e^2+p.a.at e*p.c.at e-
    (e^2+e-1)*(p.a.at e*p.d.at e)+(e^2+e-1)*(p.b.at e*p.c.at e)+p.b.at e*p.d.at e := by
  have t : T.at e = e^2+e-1 := by simp only [T,Int3.at]; push_cast; ring
  simp only [nrd,at_add,at_neg,at_mul h,t]; ring

/-- At a definite place every coordinate of a unit is bounded. -/
theorem unit_bound {e : ℝ} (h : Root e) (s : (e^2+e-1)^2 ≤ 1.6) {p : Quat} (n : p.nrd = ⟨1,0,0⟩) :
    |p.a.at e| ≤ 1.7 ∧ |p.b.at e| ≤ 1.7 ∧ |p.c.at e| ≤ 1.7 ∧ |p.d.at e| ≤ 1.7 := by
  have k := nrd_at h p
  rw [n,show (⟨1,0,0⟩ : Int3).at e = 1 by simp [Int3.at]] at k
  generalize e^2+e-1 = t at *
  generalize p.a.at e = a at *; generalize p.b.at e = b at *
  generalize p.c.at e = c at *; generalize p.d.at e = d at *
  have x : (3-t^2)/4*(c^2+d^2) ≤ 1 := by nlinarith [sq_nonneg (a+c/2-t*d/2),sq_nonneg (b+t*c/2+d/2)]
  have y : (3-t^2)/4*(a^2+b^2) ≤ 1 := by nlinarith [sq_nonneg (c+a/2+t*b/2),sq_nonneg (d-t*a/2+b/2)]
  have w (r q' : ℝ) (q : (3-t^2)/4*(r^2+q'^2) ≤ 1) : |r| ≤ 1.7 ∧ |q'| ≤ 1.7 := by
    have : r^2+q'^2 ≤ 1.7^2 := by nlinarith [sq_nonneg r,sq_nonneg q',mul_nonneg (sub_nonneg.mpr s) (add_nonneg (sq_nonneg r) (sq_nonneg q'))]
    exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q']) (by norm_num),abs_le_of_sq_le_sq (by nlinarith [sq_nonneg r]) (by norm_num)⟩
  exact ⟨(w a b y).1,(w a b y).2,(w c d x).1,(w c d x).2⟩
end Quat
end
end Klein.Order
