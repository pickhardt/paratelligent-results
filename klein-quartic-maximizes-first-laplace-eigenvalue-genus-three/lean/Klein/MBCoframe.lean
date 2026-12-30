import HLMetric
/-! # Scalar Dirichlet integral in coframe coordinates

Take the columns of the deformed coframe. Their determinant
gives area and their Gram matrix gives the metric. The adjugate
formula for the inverse metric is related here to the components
of a covector in the target orthonormal frame. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


open Complex
namespace Coframe

def det (a b : ℂ) := a.re*b.im-a.im*b.re
def first (s : ℝ) (m : ℂ) : ℂ := (s:ℂ) * (1+m)
def second (s : ℝ) (m : ℂ) : ℂ := (s:ℂ) * Complex.I * (1-m)
def area (s : ℝ) (m : ℂ) := det (first s m) (second s m)
def gram (a b : ℂ) := a.re*b.re + a.im*b.im
def dirichlet (s : ℝ) (m v : ℂ) :=
  let a := first s m
  let b := second s m
  (gram b b * v.re^2 - 2 * gram a b * v.re*v.im + gram a a * v.im^2) / det a b
def dual (s : ℝ) (m v : ℂ) :=
  (v - shear m v) / ((s*(1-‖m‖^2):ℝ):ℂ)

theorem area_eq (s : ℝ) (m : ℂ) : area s m = s^2*(1-‖m‖^2) := by
  simp [area,det,first,second,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem inverse {s : ℝ} (ps : 0 < s) {m : ℂ} (hm : ‖m‖ < 1) (v : ℂ) :
    v = (s:ℂ) * (dual s m v + shear m (dual s m v)) := by
  have p : 0 < 1-‖m‖^2 := by nlinarith only [hm,norm_nonneg m]
  have d : ((s*(1-‖m‖^2):ℝ):ℂ) ≠ 0 := by exact_mod_cast (mul_pos ps p).ne'
  rw [dual,show ∀ a b : ℂ, shear m (a/b) = shear m a / conj b by
    intro a b; rw [shear,shear,map_div₀,mul_div_assoc],conj_ofReal,←add_div]
  rw [show shear m (v - shear m v) = shear m v - shear m (shear m v) by
    rw [shear,map_sub,mul_sub]; rfl,shear_sq]
  rw [←mul_div_assoc,eq_div_iff d]
  push_cast
  ring

theorem coefficient {s : ℝ} (ps : 0 < s) {m : ℂ} (hm : ‖m‖ < 1) (v : ℂ) :
    dirichlet s m v = area s m * ‖dual s m v‖^2 := by
  rw [area_eq,covector hm (inverse ps hm v)]
  have e : det (first s m) (second s m) = s^2*(1-‖m‖^2) := area_eq _ _
  dsimp only [dirichlet,energy]
  rw [e]
  have p : 0 < 1-‖m‖^2 := by nlinarith only [hm,norm_nonneg m]
  rw [div_eq_div_iff (mul_pos (sq_pos_of_pos ps) p).ne' p.ne']
  simp [gram,first,second,shear,Complex.sq_norm,Complex.normSq_apply]
  ring

#print axioms coefficient
end Coframe
end
end Klein.Stability.ComplexTest
