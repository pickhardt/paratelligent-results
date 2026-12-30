import QDSection

/-! For X = 1, write y = Y/X, z = Z/X. Over the punctured u-plane
the equation becomes y^7 = -1/(u²(u+1)), z = 1/(y²u). -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open Finset
namespace CyclicCover

def rhs (u : ℂ) := -1 / (u^2*(u+1))
def third (u y : ℂ) := 1 / (y^2*u)
structure Sheet (u y z : ℂ) : Prop where
  a : u ≠ 0
  b : u+1 ≠ 0
  e : y^7 = rhs u
  f : z = third u y

variable {u y z : ℂ}

theorem rhs_ne (a : u ≠ 0) (b : u+1 ≠ 0) : rhs u ≠ 0 :=
  div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ a) b)

def root (u : ℂ) := Complex.exp (Complex.log (rhs u) / 7)

theorem sheet (a : u ≠ 0) (b : u+1 ≠ 0) :
    Sheet u (root u) (third u (root u)) := by
  refine ⟨a,b,?_,rfl⟩
  rw [root,← Complex.exp_nat_mul]
  convert Complex.exp_log (rhs_ne a b) using 1
  push_cast
  ring

namespace Sheet
variable (s : Sheet u y z)
include s
theorem first : y ≠ 0 := by
  intro e
  exact rhs_ne s.a s.b (by rw [←s.e,e];norm_num)

theorem last : z ≠ 0 := by
  rw [s.f,third]
  exact div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ s.first) s.a)

theorem weighs : y^2*z = 1/u := by
  rw [s.f,third]
  have e := s.first
  have f := s.a
  field_simp

theorem lies : Cone ![1,y,z] := by
  have a := s.a
  have b := s.first
  have e := s.e
  unfold rhs at e
  have r := (eq_div_iff (mul_ne_zero (pow_ne_zero 2 a) s.b)).mp e
  refine ⟨fun h => one_ne_zero (congrFun h 0 : (1:ℂ) = 0),?_⟩
  rw [s.f,third]
  simp only [klein,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  field_simp
  linear_combination y^2*u*r

theorem rotate {v : ℂ} (hv : v^7=1) : Sheet u (v*y) ((v⁻¹)^2*z) := by
  have n : v ≠ 0 := by intro e; rw [e] at hv; norm_num at hv
  refine ⟨s.a,s.b,by rw [mul_pow,hv,one_mul,s.e],?_⟩
  rw [s.f,third,third,mul_pow,mul_assoc,one_div,one_div,mul_inv,inv_pow,mul_inv,mul_inv]

theorem seventh : z^7 = (u+1)^2/u^3 := by
  rw [s.f,third,div_pow,mul_pow,←pow_mul,show 2*7=7*2 by decide,pow_mul,s.e,rhs]
  have a := s.a
  have h := s.b
  field_simp
  ring
end Sheet

theorem fiber (hy : y ≠ 0) (hz : z ≠ 0) (k : klein ![1,y,z] = 0) :
    ∃ v, Sheet v y z := by
  let v := 1/(y^2*z)
  have e : v ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ hy) hz)
  have h : y+y^3*z+z^3=0 := by simpa [klein] using k
  have l : y^7 * (v^2*(v+1)) = -1 := by
    unfold v
    field_simp
    linear_combination y^6*h
  have n : v+1 ≠ 0 := by intro a;rw [a] at l;norm_num at l
  exact ⟨v,e,n,(eq_div_iff (mul_ne_zero (pow_ne_zero _ e) n)).mpr l,
    by unfold third v;field_simp⟩

end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
