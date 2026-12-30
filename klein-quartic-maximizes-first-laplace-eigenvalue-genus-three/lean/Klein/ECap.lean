import CKReference
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Exact upper bounds for three short crossing costs

The heptagon polynomial and three angle doublings suffice. No numerical
integration, rounding, or native reductions are used.
-/
namespace Klein.Hexagonal.KleinMap
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 28000

private theorem price_cosh : 1.12348 ≤ cosh scale ∧ cosh scale ≤ 1.1235 := by
  let u := 2*π/7
  let z := 2*cos u
  have k : cosh scale = (1+z)/2 := by unfold z u; rw [polygon];ring
  have m : 1 < cosh scale := by
    rw [← cosh_zero,cosh_lt_cosh,abs_zero,abs_of_pos scale_pos]
    exact scale_pos
  have lo : 1 < z := by linarith only [m,k]
  have hi : z < 2 := by
    have a := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show u ≤ π by unfold u;linarith [pi_pos])
      (show 0 < u by unfold u;linarith [pi_pos])
    rw [cos_zero] at a
    unfold z
    linarith only [a]
  have e : cos (2*(2*u)) = cos (3*u) := by
    rw [show 2*(2*u) = 2*π - 3*u by unfold u;ring,cos_two_pi_sub]
  rw [cos_two_mul,cos_two_mul,cos_three_mul] at e
  have r : z^3 + z^2 - 2*z -1 = 0 := by
    apply (mul_eq_zero.mp (show (z-2)*(z^3+z^2-2*z-1) = 0 by
      unfold z; linarith only [e])).resolve_left
    exact sub_ne_zero.mpr hi.ne
  have f (a : ℝ) : (z-a) * (z^2 + (a+1)*z + a^2+a-2) = -(a^3+a^2-2*a-1) := by
    linear_combination r
  constructor
  · have u : 1.24696 ≤ z := by
      by_contra! h
      have q : 0 < z^2 + (1.24696+1)*z + 1.24696^2 + 1.24696-2 := by
        linarith only [lo,sq_nonneg z]
      linarith only [f 1.24696,mul_neg_of_neg_of_pos (sub_neg.mpr h) q]
    linarith only [k,u]
  · have u : z ≤ 1.247 := by
      by_contra! h
      have q : 0 < z^2 + (1.247+1)*z + 1.247^2 + 1.247-2 := by
        linarith only [lo,sq_nonneg z]
      linarith only [f 1.247,mul_pos (sub_pos.mpr h) q]
    linarith only [k,u]

private theorem twice_cosh (t : ℝ) : cosh (2*t) = 2*cosh t^2 - 1 := by
  rw [cosh_two_mul,sinh_sq]
  ring

private theorem price_double : 1.5244 ≤ cosh (2*scale) ∧ cosh (2*scale) ≤ 1.5246 := by
  rw [twice_cosh]
  exact ⟨by linarith only [pow_le_pow_left₀ (by norm_num) price_cosh.1 2],
    by linarith only [pow_le_pow_left₀ (cosh_pos scale).le price_cosh.2 2]⟩

private theorem price_triple : cosh (3*scale) ≤ 2.303 := by
  have q : cosh (3*scale) = (2*cosh (2*scale)-1) * cosh scale := by
    rw [show 3*scale = 2*scale + scale by ring,cosh_add]
    have b := cosh_sub (2*scale) scale
    rw [show 2*scale-scale=scale by ring] at b
    linarith only [b]
  rw [q]
  have k : 2*cosh (2*scale)-1 ≤ 2*1.5246-1 := by linarith only [price_double.2]
  exact (mul_le_mul k price_cosh.2 (cosh_pos _).le (by norm_num)).trans (by norm_num)

private theorem price_four : 2.64 ≤ cosh (4*scale) - 1 := by
  rw [show 4*scale=2*(2*scale) by ring,twice_cosh]
  linarith only [pow_le_pow_left₀ (by norm_num) price_double.1 2]

private theorem coarse {x : ℝ} (hx : 0 ≤ x) : 1 + x^2/2 ≤ cosh x := by
  have k := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
  have h : cosh x = 1 + 2*sinh (x/2)^2 := by
    calc
      _ = cosh (2*(x/2)) := congrArg cosh (by ring)
      _ = _ := by rw [cosh_two_mul];linarith only [cosh_sq_sub_sinh_sq (x/2)]
  rw [h]
  linarith only [pow_le_pow_left₀ (by positivity) k 2]

private theorem double_lower {x a : ℝ} (p : 0 ≤ a) (h : a ≤ cosh x) :
    2*a^2-1 ≤ cosh (2*x) := by
  rw [twice_cosh]
  linarith only [pow_le_pow_left₀ p h 2]

private theorem low_small : 1.779 ≤ cosh 1.18 := by
  have h := coarse (show (0:ℝ) ≤ 1.18/8 by norm_num)
  have k := double_lower (by norm_num) (double_lower (by norm_num) (double_lower (by norm_num) h))
  rw [show (1.18:ℝ) = 2*(2*(2*(1.18/8))) by norm_num]
  exact le_trans (by norm_num) k

private theorem low_big : 2.456 ≤ cosh 1.55 := by
  have h := coarse (show (0:ℝ) ≤ 1.55/8 by norm_num)
  have k := double_lower (by norm_num) (double_lower (by norm_num) (double_lower (by norm_num) h))
  rw [show (1.55:ℝ) = 2*(2*(2*(1.55/8))) by norm_num]
  exact le_trans (by norm_num) k

theorem price_formula (j : ℝ) :
    Klein.Pants.seam scale * cosh (j*scale) * cosh ((j+1)*scale) -
      sinh (j*scale) * sinh ((j+1)*scale) =
    cosh scale + cosh (j*scale) * cosh ((j+1)*scale) / (cosh (4*scale)-1) := by
  have w : 0 < cosh (4*scale)-1 := by linarith only [price_four]
  have m := cosh_sub ((j+1)*scale) (j*scale)
  rw [show (j+1)*scale-j*scale=scale by ring] at m
  unfold Klein.Pants.seam
  field_simp
  linear_combination -(cosh (4*scale)-1) * m

private theorem price_mono {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    cosh (t*scale) ≤ cosh (u*scale) := by
  rw [cosh_le_cosh,abs_of_nonneg (mul_nonneg ht scale_pos.le),
    abs_of_nonneg (mul_nonneg (ht.trans htu) scale_pos.le)]
  exact mul_le_mul_of_nonneg_right htu scale_pos.le

theorem price_cap (j : ℕ) (h : j < 3) (r : ℝ) (hr : 0 ≤ r)
    (e : Real.cosh r = Klein.Pants.seam scale * Real.cosh ((j:ℝ)*scale) *
      Real.cosh (((j:ℝ)+1)*scale) -
      Real.sinh ((j:ℝ)*scale) * Real.sinh (((j:ℝ)+1)*scale)) :
    r ≤ if j = 2 then 1.55 else 1.18 := by
  rw [price_formula] at e
  by_cases k : j = 2
  · rw [if_pos k]
    rw [← abs_of_nonneg hr,← abs_of_nonneg (show (0:ℝ) ≤ 1.55 by norm_num),← cosh_le_cosh,e]
    rw [k, Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num]
    have p := mul_le_mul price_double.2 price_triple (cosh_pos _).le (by norm_num)
    have q := div_le_div₀ (by norm_num : (0:ℝ) ≤ 1.5246 * 2.303)
      p (by norm_num) price_four
    linarith only [price_cosh.2,q,low_big]
  · rw [if_neg k]
    rw [← abs_of_nonneg hr,← abs_of_nonneg (show (0:ℝ) ≤ 1.18 by norm_num),← cosh_le_cosh,e]
    have s : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    have u := price_mono (by positivity) s
    rw [one_mul] at u
    have v := price_mono (t:=(j:ℝ)+1) (u:=2) (by positivity) (by linarith only [s])
    have p := mul_le_mul (u.trans price_cosh.2) (v.trans price_double.2) (cosh_pos _).le
      (by norm_num)
    have q := div_le_div₀ (by norm_num : (0:ℝ) ≤ 1.1235 * 1.5246)
      p (by norm_num) price_four
    linarith only [price_cosh.2,q,low_small]

#print axioms price_cap
end
end Klein.Hexagonal.KleinMap
