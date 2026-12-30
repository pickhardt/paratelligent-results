import PeriodPath

/-! A direct route from the reference cycles to the perturbed curve.
The four circles are rotations of |x - 1/2| = 3/4. The estimate controls
the branch of the inverse square root along the whole deformation. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1400000

def Round (x : ℂ) := ∃ u w : ℂ, ‖u‖ = 1 ∧ u^4 = 1 ∧ x = u*w ∧ ‖w-1/2‖ = 3/4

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

private def cap (r : ℝ) := 2 * (0.045*r^3 + (0.064*r^2 + 0.0135))
private theorem inc {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) : cap r ≤ cap s := by
  unfold cap
  gcongr

private theorem bound (w : ℂ) (hw : ‖w-1/2‖ = 3/4) :
    cap ‖w‖ ≤ ‖w^5-w‖ := by
  obtain ⟨lo,hi,re,dist⟩ := coords w hw
  by_cases sr : ‖w‖ ≤ 3/4
  · have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) sr 4) (norm_nonneg w)
    have t := norm_sub_norm_le w (w^5)
    rw [norm_pow,norm_sub_rev] at t
    exact (inc (norm_nonneg _) sr).trans (by unfold cap; linarith only [b,t,lo])
  rw [show w^5-w = w*(w-1)*(w+1)*(w^2+1) by ring, norm_mul, norm_mul, norm_mul]
  have rr : (3/4:ℝ)^2 ≤ ‖w‖^2 := pow_le_pow_left₀ (by norm_num) (le_of_not_ge sr) 2
  have b := Complex.re_le_norm (w+1)
  rw [Complex.add_re,Complex.one_re] at b
  have c := factor w
  by_cases sm : ‖w‖ ≤ 1
  · have l : (3:ℝ)/4 ≤ ‖w-1‖ := le_of_sq_le_sq (by
      linarith only [dist,pow_le_pow_left₀ (norm_nonneg _) sm 2]) (norm_nonneg _)
    have m : 1 ≤ ‖w+1‖ := by linarith only [b,re,rr]
    have n : (1:ℝ)/2 ≤ ‖w^2+1‖ := by linarith only [c,re,rr]
    refine (inc (norm_nonneg _) sm).trans (le_trans
      (b := (3/4:ℝ)*(3/4)*1*(1/2)) (by norm_num [cap]) ?_)
    have r := le_of_not_ge sr
    gcongr
  · have l : (1:ℝ)/4 ≤ ‖w-1‖ := le_of_sq_le_sq (by
      linarith only [dist,pow_le_pow_left₀ (norm_nonneg _) hi 2]) (norm_nonneg _)
    have r := le_of_not_ge sm
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) r 2
    have m : 1.68 ≤ ‖w+1‖ := by linarith only [b,re,sq]
    have n : 1.37 ≤ ‖w^2+1‖ := by linarith only [c,re,sq]
    refine (inc (norm_nonneg _) hi).trans (le_trans
      (b := (1:ℝ)*(1/4)*1.68*1.37) (by norm_num [cap]) ?_)
    gcongr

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

def CircleCycle (γ : Cycle) := ∀ t ∈ Set.Icc (0:ℝ) 1, Round (γ.x t)

theorem CircleCycle.small {γ : Cycle} (hc : CircleCycle γ) (a : Parameters) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, ‖γ.ratio a t‖ ≤ 1/2 := by
  intro t ht
  have b := circle_bound a _ (hc t ht)
  rw [Cycle.ratio,norm_div,div_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero 2 (γ.y_ne t ht))),
    γ.equation t ht]
  linarith only [b]

#print axioms CircleCycle.small
end
end Bolza.PC
