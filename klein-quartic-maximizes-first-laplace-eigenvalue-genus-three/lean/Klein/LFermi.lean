import LPlane
import Mathlib.Data.Complex.ExponentialBounds

/-! # A cyclic cover in Fermi coordinates

The longitudinal variable covers an eighth of a primitive period. -/
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

namespace Fermi
def root (x : ℝ) := √(1+x^2)
def plane (x t : ℝ) : Plane := (x,root x * sinh t)
theorem pos (x : ℝ) : 0 < root x := by unfold root; positivity

theorem time_eq (x t : ℝ) : time (plane x t) = root x * cosh t := by
  have h : (root x)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have ht : 1+x^2+(root x*sinh t)^2 = (root x*cosh t)^2 := by
    rw [mul_pow,mul_pow,h,cosh_sq];ring
  exact (congrArg Real.sqrt ht).trans (Real.sqrt_sq (mul_nonneg (pos x).le (cosh_pos t).le))

theorem sep (x t y s : ℝ) : separation (plane x t) (plane y s) =
    root x * root y * cosh (t-s) - x*y := by
  rw [separation,time_eq,time_eq,cosh_sub]
  dsimp only [plane]
  ring

theorem radial (r : Bool) {i : ℕ} (hi : i ∈ Finset.range 15)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : root (coord r i x) ≤ 3 := by
  have z : (i:ℝ) ≤ 14 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have y : |coord r i x| ≤ 2.5 := by
    cases r <;> norm_num [coord,Axis.dist,sign] <;> rw [abs_le] <;>
      constructor <;> linarith only [z,hx.1,hx.2,Nat.cast_nonneg (α:=ℝ) i]
  have e := pow_le_pow_left₀ (abs_nonneg _) y 2
  rw [sq_abs] at e
  apply Real.sqrt_le_iff.mpr
  constructor <;> linarith only [e]

def t (l : ℝ) (j : Fin 8) (y : ℝ) := l/8 * (j.val+y)
def map (l : ℝ) (i : ℕ) (r : Bool) (j : Fin 8) (p : Plane) :=
  plane (coord r i p.1) (t l j p.2)

variable {l ell : ℝ} {i : ℕ} (r : Bool) (j : Fin 8)

theorem injective (hl : 0 < l) : Function.Injective (map l i r j) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  change (coord r i x, root (coord r i x) * sinh (t l j y)) =
    (coord r i u,root (coord r i u) * sinh (t l j v)) at e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  obtain rfl := coord_inj r i a
  have s := sinh_injective (mul_left_cancel₀ (pos _).ne' b)
  exact Prod.ext rfl (add_left_cancel (mul_left_cancel₀ (show l/8 ≠ 0 by positivity) s))

theorem small (hl : l/2 ∈ box) (he : 3.92932 < ell) (hi : i ∈ Finset.range 15)
    (p : Plane) (hp : p ∈ Q) (q : Plane) (hq : q ∈ Q) :
    separation (map l i r j p) (map l i r j q) < cosh ell := by
  have lpos : 0 < l := by linarith only [hl.1]
  have b : |t l j p.2 - t l j q.2| ≤ 1 := by
    rw [t,t,← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos (by positivity : 0 < l/8)]
    have a : |p.2-q.2| ≤ 1 := abs_le.mpr (by constructor <;>
      linarith only [hp.2.1,hp.2.2,hq.2.1,hq.2.2])
    exact (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ l/8)).trans (by linarith only [hl.2])
  have e : cosh (t l j p.2 - t l j q.2) ≤ 2 := by
    have u : cosh 1 ≤ 2 := by
      have k := exp_le_one_iff.mpr (by norm_num : -(1:ℝ) ≤ 0)
      rw [cosh_eq]; linarith only [k,exp_one_lt_d9]
    exact (cosh_le_cosh.mpr (by simpa only [abs_one] using b)).trans u
  have a : 0 ≤ coord r i p.1 * coord r i q.1 := by
    have u : 0 ≤ Axis.dist i p.1 := div_nonneg (add_nonneg (Nat.cast_nonneg _) hp.1.1) (by norm_num)
    have v : 0 ≤ Axis.dist i q.1 := div_nonneg (add_nonneg (Nat.cast_nonneg _) hq.1.1) (by norm_num)
    cases r <;> norm_num [coord,sign] <;> exact mul_nonneg u v
  have d := mul_le_mul (radial r hi hp.1) (radial r hi hq.1) (pos _).le (by norm_num)
  have g := mul_le_mul d e (cosh_pos _).le (by norm_num)
  unfold map
  rw [sep]
  linarith only [g,a,large he]

#print axioms small

end Fermi
end Patches
end
end Klein.Spline.Deck
