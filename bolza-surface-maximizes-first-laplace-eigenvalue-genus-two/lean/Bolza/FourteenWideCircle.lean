import PeriodCircle
import FourteenWideSeries

/-! On each of the same four reference circles the perturbation is
at most half of the unperturbed polynomial, even in the larger box.
The inner radial intervals use the reverse triangle inequality.
Outside them the distance to 1 decreases while the lower bounds for
the factors at −1 and ±i increase. -/
namespace Bolza.PC.Wide
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

private theorem coords (w : ℂ) (hw : ‖w-1/2‖ = 3/4) :
    1/4 ≤ ‖w‖ ∧ ‖w‖ ≤ 5/4 ∧ w.re = ‖w‖^2 - 5/16 ∧
    ‖w-1‖^2 = 13/8-‖w‖^2 := by
  have t := norm_sub_le w (1/2)
  have v := norm_add_le (w-1/2) (1/2)
  rw [sub_add_cancel] at v
  norm_num [norm_div] at t v
  refine ⟨by linarith, by linarith, ?_⟩
  have a := congrArg (fun x : ℝ => x^2) hw
  dsimp only at a
  rw [Complex.sq_norm] at a
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im] at a ⊢
  norm_num at a
  constructor <;> linarith only [a]

private theorem factor (w : ℂ) : 2*w.re ≤ ‖w^2+1‖ := by
  have e : ‖w^2+1‖^2 = (‖w‖^2-1)^2 + (2*w.re)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im]
    ring
  exact le_of_sq_le_sq (by linarith only [e,sq_nonneg (‖w‖^2-1)]) (norm_nonneg _)

private def cap (r : ℝ) := 2 * (0.083*r^3 + (0.172*r^2 + 0.041))
private theorem inc {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : cap r ≤ cap s := by
  unfold cap
  gcongr


private theorem bound (w : ℂ) (hw : ‖w-1/2‖ = 3/4) :
    cap ‖w‖ ≤ ‖w^5-w‖ := by
  obtain ⟨lo,hi,re,dist⟩ := coords w hw
  have inner (l r : ℝ) (hl : l ≤ ‖w‖) (hr : ‖w‖ ≤ r)
      (hp : r^4 ≤ 1) (hn : cap r ≤ l*(1-r^4)) :
      cap ‖w‖ ≤ ‖w^5-w‖ := by
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 4) (norm_nonneg w)
    have t := norm_sub_norm_le w (w^5)
    rw [norm_pow,norm_sub_rev] at t
    have e := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hp)
    exact (inc (norm_nonneg _) hr).trans (hn.trans (by linarith only [b,t,e]))
  rcases le_total ‖w‖ (1/2) with h|l
  · exact inner _ _ lo h (by norm_num) (by norm_num [cap])
  rcases le_total ‖w‖ (5/8) with h|m
  · exact inner _ _ l h (by norm_num) (by norm_num [cap])
  rcases le_total ‖w‖ (3/4) with h|n
  · exact inner _ _ m h (by norm_num) (by norm_num [cap])
  have b := Complex.re_le_norm (w+1)
  rw [Complex.add_re,Complex.one_re] at b
  have c := factor w
  have outer (l r d : ℝ) (hl : l ≤ ‖w‖) (hr : ‖w‖ ≤ r)
      (hlp : 0 ≤ l) (hdp : 0 ≤ d) (hp : 0 ≤ 2*l^2-5/8)
      (hd : d^2 ≤ 13/8-r^2)
      (hn : cap r ≤ l*d*(l^2+11/16)*(2*l^2-5/8)) :
      cap ‖w‖ ≤ ‖w^5-w‖ := by
    have L := pow_le_pow_left₀ hlp hl 2
    have R := pow_le_pow_left₀ (norm_nonneg _) hr 2
    have d₁ : d ≤ ‖w-1‖ := le_of_sq_le_sq (by linarith only [dist,R,hd]) (norm_nonneg _)
    have d₂ : l^2+11/16 ≤ ‖w+1‖ := by linarith only [b,re,L]
    have d₃ : 2*l^2-5/8 ≤ ‖w^2+1‖ := by linarith only [c,re,L]
    rw [show w^5-w = w*(w-1)*(w+1)*(w^2+1) by ring, norm_mul, norm_mul, norm_mul]
    refine (inc (norm_nonneg _) hr).trans (hn.trans ?_)
    gcongr
  rcases le_total ‖w‖ 0.8 with h|l₁
  · apply outer _ _ 0.95 n h <;> norm_num [cap]
  rcases le_total ‖w‖ 0.9 with h|l₂
  · apply outer _ _ 0.9 l₁ h <;> norm_num [cap]
  rcases le_total ‖w‖ 1 with h|l₃
  · apply outer _ _ 0.75 l₂ h <;> norm_num [cap]
  rcases le_total ‖w‖ 1.175 with h|l₄
  · apply outer _ _ 0.49 l₃ h <;> norm_num [cap]
  apply outer _ _ 0.25 l₄ hi <;> norm_num [cap]

theorem circle_bound (a : Parameters) (x : ℂ) (hx : Round x) :
    2 * ‖a.b*x^3 + (a.c*x^2 + a.e)‖ ≤ ‖x^5-x‖ := by
  have ub : 2 * ‖a.b*x^3 + (a.c*x^2 + a.e)‖ ≤ cap ‖x‖ := by
    have e := (norm_add_le (a.b*x^3) (a.c*x^2+a.e)).trans
      (add_le_add le_rfl (norm_add_le _ _))
    simp only [norm_mul,norm_pow] at e
    unfold cap
    have b := a.hb
    have c := a.hc
    have d := a.he
    exact mul_le_mul_of_nonneg_left (e.trans (by gcongr)) (by norm_num)
  apply ub.trans
  obtain ⟨u,w,hu,h4,rfl,hw⟩ := hx
  rw [mul_pow,show u^5 = u by rw [pow_succ,h4,one_mul],← mul_sub,
    norm_mul,norm_mul,hu,one_mul,one_mul]
  exact bound w hw

theorem circle_half (a : Parameters) (x : ℂ) (hx : Round x) :
    ‖a.b*x^3 + (a.c*x^2 + a.e)‖ ≤ (1/2)*‖x^5-x‖ := by
  linarith only [circle_bound a x hx]

#print axioms circle_bound
#print axioms circle_half
end
end Bolza.PC.Wide
