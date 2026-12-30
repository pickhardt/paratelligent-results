import KAnalyticSlices
import Geometry8

/-! Instantiation on the (2,3,7) mirror triangle. The normal branch
rotates the Euclidean unit tangent by i before continuation. The geometry
is fixed by π/7 and the real square roots used by the numerical program. -/
namespace Klein.Column
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000

theorem norm_geoPhase (x : ℝ) : ‖geoPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

namespace Slice

theorem boundP : ‖(edgeP:ℂ)‖ ≤ 0.3 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [ep.1,ep.2]

theorem boundQ : ‖(edgeQ:ℂ)‖ ≤ 0.301 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [eqb.1,eqb.2]

theorem boundR : ‖(geoRad:ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [geoRadius.1,geoRadius.2]

theorem boundU : ‖(angle:ℂ)‖ ≤ 0.075 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [edgeAngle.1,edgeAngle.2]

def rotate (normal : Bool) : ℂ := if normal then Complex.I else 1

theorem rotate_norm (normal : Bool) : ‖rotate normal‖ = 1 := by
  cases normal <;> simp [rotate]

def straight (r : ℝ) (hr : ‖(r:ℂ)‖ ≤ 0.301) (θ : ℝ) (normal : Bool) : Slice :=
  line (r * geoPhase θ) (r * conj (geoPhase θ)) (rotate normal * geoPhase θ)
    (conj (rotate normal * geoPhase θ))
    (by simpa only [norm_mul,norm_geoPhase,mul_one] using hr)
    (by simpa only [norm_mul,Complex.norm_conj,norm_geoPhase,mul_one] using hr)
    (by simp [norm_mul,norm_geoPhase,rotate_norm])
    (by simp [norm_mul,norm_geoPhase,rotate_norm])

def circular (normal : Bool) : Slice :=
  arc ht geoRad (-(Complex.I * angle)) (Complex.I * angle)
    (rotate normal * Complex.I) (conj (rotate normal * Complex.I))
    boundR
    (by rw [← Complex.ofReal_sub]; exact boundP)
    (by simpa only [norm_neg,norm_mul,Complex.norm_I,one_mul] using boundU)
    (by simpa only [norm_mul,Complex.norm_I,one_mul] using boundU)
    (by simp [norm_mul,rotate_norm])
    (by simp [norm_mul,rotate_norm])

def mirror (s : ℕ) (normal : Bool) : Slice :=
  if s = 0 then straight edgeQ boundQ t₀ normal
  else if s = 1 then straight edgeP (boundP.trans (by norm_num)) 0 normal
  else circular normal

def speed (s : ℕ) : ℂ :=
  if s = 0 then edgeQ else if s = 1 then edgeP else (geoRad:ℂ)*angle

theorem speed_bound (s : ℕ) : ‖speed s‖ ≤ 1 := by
  unfold speed
  split
  · exact boundQ.trans (by norm_num)
  split
  · exact boundP.trans (by norm_num)
  rw [norm_mul]
  exact (mul_le_mul boundR boundU (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem factor (s : ℕ) (normal : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    EdgeAnalytic (fun y => ((c * speed s)/2) *
      (1 - (mirror s normal).z y * (mirror s normal).w y)) 1 := by
  apply factor_bound
  rw [norm_mul]
  exact (mul_le_mul hc (speed_bound s) (norm_nonneg _) zero_le_one).trans (by norm_num)

#print axioms mirror
#print axioms factor
end Slice
end
end Klein.Column
