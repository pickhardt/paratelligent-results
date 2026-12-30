import LBSlice

/-! # The arclength density on each mirror side -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

open Slice

theorem center_small {y : ℝ} (h : |y| ≤ 1) : ‖center y‖ ≤ 1 := by
  rw [center,norm_div,Complex.norm_two]
  have v := norm_add_le (1:ℂ) (y:ℂ)
  rw [norm_one,Complex.norm_real,Real.norm_eq_abs] at v
  linarith

theorem bent {y : ℝ} (h : |y| ≤ 1) :
    ‖(ht:ℂ) - geoRad * spiral (-(Complex.I * angle)) y‖ ≤ 0.6 := by
  let w : ℂ := -(Complex.I * angle)
  have d : ‖w‖ ≤ 0.075 := by simp only [w,norm_neg,norm_mul,Complex.norm_I,one_mul]; exact boundU
  have t : ‖w*center y‖ ≤ 0.075 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (center_small h)).trans d
  have q : ‖spiral w y - 1‖ ≤ 0.15 :=
    (Complex.norm_exp_sub_one_le (t.trans (by norm_num))).trans (by linarith)
  rw [show (ht:ℂ) - geoRad * spiral w y =
    ((ht:ℂ)-geoRad) - geoRad * (spiral w y - 1) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have e : ‖(ht:ℂ)-geoRad‖ ≤ 0.3 := by rw [← Complex.ofReal_sub]; exact boundP
  linarith only [e,mul_le_mul boundR q (norm_nonneg _) (by norm_num)]

theorem radius (s : Wall) (y : ℝ) (h : |y| ≤ 1) : ‖pt s y‖ ≤ 0.6 := by
  fin_cases s
  · change ‖((edgeQ:ℂ)*geoPhase t₀) * center y‖ ≤ _
    rw [norm_mul,norm_mul,norm_geoPhase,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (center_small h)).trans (boundQ.trans (by norm_num))
  · change ‖((edgeP:ℂ)*geoPhase 0) * center y‖ ≤ _
    rw [norm_mul,norm_mul,norm_geoPhase,mul_one]
    exact (mul_le_of_le_one_right (norm_nonneg _) (center_small h)).trans (boundP.trans (by norm_num))
  · exact bent h

theorem conformal (s : Wall) (y : ℝ) (h : |y| ≤ 1) :
    0.32 ≤ factor (pt s y) ∧ |factor (pt s y)| ≤ 1 := by
  have t := pow_le_pow_left₀ (norm_nonneg _) (radius s y h) 2
  rw [factor,abs_le]
  constructor
  · linarith
  · constructor <;> linarith only [t,sq_nonneg ‖pt s y‖]

theorem speed_small (s : Wall) : ‖speed s‖ ≤ 0.301 := by
  fin_cases s
  · exact boundQ
  · exact boundP.trans (by norm_num)
  · change ‖(geoRad:ℂ)*angle‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul boundR boundU (norm_nonneg _) (by norm_num)).trans (by norm_num)

def density (s : Wall) (y : ℝ) := ‖speed s‖ / (2*factor (pt s y))

theorem density_small (s : Wall) (y : ℝ) (h : |y| ≤ 1) : density s y ≤ 1/2 := by
  have u := (conformal s y h).1
  rw [density,div_le_iff₀ (by linarith : 0 < 2*factor (pt s y))]
  linarith only [u,speed_small s]

#print axioms density_small

end
end Klein.Stability.Tiles.Atlas

