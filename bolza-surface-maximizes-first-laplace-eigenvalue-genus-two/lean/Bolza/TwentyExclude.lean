import TwentySix
import Mathlib.Tactic.FinCases

/-! # Which neighboring centers can meet the sector?

The squared disk distance is controlled by the Euclidean dot product.
On the cone 0 ≤ y ≤ x/2, linearity reduces its estimate to the two rays.
For six of the eight centers, even the maximum on these rays gives
a strictly positive quadratic lower bound for the distance test. -/
namespace Bolza.Quasi.Mirrors
open Triangle (a b)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500

private theorem a_sq : 0.41 ≤ a^2 ∧ a^2 ≤ 0.42 := by
  rw [show a^2 = b from Real.sq_sqrt Triangle.b_bounds.1.le]
  unfold b
  constructor <;> nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]

private def rays (v : ℂ) := v.re ≤ 0.47 ∧ v.re + v.im / 2 ≤ 0.47

private theorem on_rays (i : Fin 8) (h : ¬ (i = 0 ∨ i = 7)) :
    rays (spin^[i.val] (a : ℂ)) := by
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have au : a ≤ 0.65 := le_of_sq_le_sq (by linarith only [a_sq.2]) (by norm_num)
  have r : Real.sqrt 2 ≤ 1.42 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have p := mul_nonneg (Real.sqrt_nonneg 2) ap
  have u := mul_le_mul r au ap (by norm_num)
  fin_cases i
  · exact False.elim (h (Or.inl rfl))
  · change rays (spin (a:ℂ))
    simp only [rays,spin_re,spin_im,Complex.ofReal_re,Complex.ofReal_im]
    constructor <;> linarith only [p,u]
  · change rays (spin (spin (a:ℂ)))
    rw [spin_twice]
    constructor <;> simp <;> linarith only [ap,au]
  · change rays (spin (spin (spin (a:ℂ))))
    rw [spin_twice]
    constructor <;> simp [spin_re,spin_im] <;> linarith only [p,u]
  · change rays (spin (spin (spin (spin (a:ℂ)))))
    rw [spin_four]
    constructor <;> simp <;> linarith only [ap,au]
  · change rays (spin (spin (spin (spin (spin (a:ℂ))))))
    rw [spin_four]
    constructor <;> simp [spin_re,spin_im] <;> linarith only [p,u]
  · change rays (spin (spin (spin (spin (spin (spin (a:ℂ)))))))
    rw [spin_four,spin_twice]
    constructor <;> simp <;> linarith only [ap,au]
  · exact False.elim (h (Or.inr rfl))

private theorem lengths (v w : ℂ) :
    ‖v-w‖^2 = ‖v‖^2 - 2*(v.re*w.re+v.im*w.im) + ‖w‖^2 ∧
    ‖1-star w*v‖^2 = 1 - 2*(v.re*w.re+v.im*w.im) + ‖v‖^2*‖w‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.star_def,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im]
  constructor <;> ring

theorem exclude {z : Triangle.Plane} (hz : z ∈ Triangle.T) (i : Fin 8)
    (h : let v := spin^[i.val] (Triangle.a : ℂ)
         ‖v - Triangle.cpx z‖^2 ≤ 0.23 * ‖1 - star (Triangle.cpx z) * v‖^2) :
    i = 0 ∨ i = 7 := by
  by_contra k
  let w := Triangle.cpx z
  let v := spin^[i.val] (Triangle.a : ℂ)
  obtain ⟨hx,hy,hs,_,_⟩ := hz
  have x : 0 < w.re := hx
  have y : 0 ≤ w.im := hy
  have side : w.im ≤ 4/9*w.re :=
    hs.trans (mul_le_mul_of_nonneg_right Triangle.b_bounds.2.le hx.le)
  obtain ⟨r,s⟩ : rays v := on_rays i k
  have dot : v.re*w.re+v.im*w.im ≤ 0.47*w.re := by
    linarith only [mul_le_mul_of_nonneg_right r (show 0 ≤ w.re-2*w.im by linarith only [x,side]),
      mul_le_mul_of_nonneg_right s y]
  have n : ‖v‖^2 = a^2 := by
    rw [show v = spin^[i.val] (a:ℂ) from rfl,norm_iterate_spin,Complex.norm_real,
      Real.norm_eq_abs,sq_abs]
  have q : w.re^2 ≤ ‖w‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    linarith only [sq_nonneg w.im]
  change ‖v-w‖^2 ≤ 0.23 * ‖1-star w*v‖^2 at h
  rw [(lengths v w).1,(lengths v w).2,n] at h
  linarith only [h,dot,a_sq.1,mul_le_mul_of_nonneg_right a_sq.2 (sq_nonneg ‖w‖),
    q,x,sq_nonneg (w.re-0.41)]

#print axioms exclude
end
end Bolza.Quasi.Mirrors
