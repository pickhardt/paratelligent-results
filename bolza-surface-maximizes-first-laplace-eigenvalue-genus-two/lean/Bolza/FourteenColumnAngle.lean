import FourteenColumnFactor

/-! Angular arithmetic-geometric mean and the product of the
linear terms. All angular averages are on the full circle. -/
namespace Bolza.Column
open MeasureTheory Set Real
noncomputable section
set_option maxHeartbeats 1700000

theorem arithmetic_mean {F : ℝ → ℝ} (fi : Integrable F circleMeasure) (fp : ∀ t, 0 < F t)
    (fl : Integrable (fun t => log (F t)) circleMeasure)
    {m : ℝ} (hm : 0 < m) (e : (∫ t, log (F t) ∂circleMeasure) = 2*π*log m) :
    m ≤ (∫ t, F t ∂circleMeasure)/(2*π) := by
  have w (t : ℝ) : log (F t) - log m ≤ F t/m - 1 := by
    rw [← log_div (fp t).ne' hm.ne']
    exact log_le_sub_one_of_pos (div_pos (fp t) hm)
  have c (L : ℝ) : Integrable (fun _ => L) circleMeasure := integrable_circle continuous_const
  have u := integral_mono (fl.sub (c (log m))) ((fi.div_const m).sub (c 1)) w
  simp only [Pi.sub_apply] at u
  rw [integral_sub fl (c _),integral_sub (fi.div_const m) (c _),integral_div,
    integral_const,integral_const,circumference,e,smul_eq_mul,smul_eq_mul,mul_one,sub_self] at u
  rw [le_div_iff₀ (by positivity : 0 < 2*π),mul_comm]
  exact (le_div_iff₀ hm).mp (sub_nonneg.mp u)

def quotient (a b d : ℂ) (u : Fin 5 → ℂ) (t : ℝ) : ℝ :=
  ‖a+b*arc 1 t‖^2 / ∏ i, ‖-u i+d*arc 1 t‖

theorem quotient_mean {a b d : ℂ} {u : Fin 5 → ℂ}
    (h : ‖a‖ ≠ ‖b‖) (hpos : 0 < ‖d‖) (hu : ∀ i, ‖u i‖ ≠ ‖d‖) :
    (max ‖a‖ ‖b‖)^2 / (∏ i, max ‖d‖ ‖u i‖) ≤
      (∫ t, quotient a b d u t ∂circleMeasure)/(2*π) := by
  have hi (i : Fin 5) : ‖-u i‖ ≠ ‖d‖ := by rw [norm_neg]; exact hu i
  have hn : ∀ t, 0 < ‖a+b*arc 1 t‖ := fun t => norm_pos_iff.mpr (linear_ne h t)
  have hn' (i : Fin 5) (t : ℝ) : 0 < ‖-u i+d*arc 1 t‖ := by
    exact norm_pos_iff.mpr (linear_ne (hi i) t)
  have hd (t : ℝ) : 0 < ∏ i, ‖-u i+d*arc 1 t‖ := Finset.prod_pos (fun i _ => hn' i t)
  have ht : Continuous (quotient a b d u) := by
    unfold quotient
    exact Continuous.div (by unfold arc; fun_prop) (by unfold arc; fun_prop) (fun t => (hd t).ne')
  have hp (t : ℝ) : 0 < quotient a b d u t := div_pos (pow_pos (hn t) _) (hd t)
  have hm : 0 < max ‖a‖ ‖b‖ := by
    rcases lt_or_gt_of_ne h with e|e
    · exact lt_max_of_lt_right ((norm_nonneg a).trans_lt e)
    · exact lt_max_of_lt_left ((norm_nonneg b).trans_lt e)
  have ht' (i : Fin 5) : 0 < max ‖d‖ ‖u i‖ := lt_max_of_lt_left hpos
  apply arithmetic_mean (integrable_circle ht) hp (integrable_circle (ht.log (fun t => (hp t).ne')))
    (div_pos (pow_pos hm 2) (Finset.prod_pos fun i _ => ht' i))
  let f (i : Fin 5) (t : ℝ) := log ‖-u i + d*arc 1 t‖
  have fi (i : Fin 5) (_ : i ∈ Finset.univ) : Integrable (f i) circleMeasure := by
    exact linear_int (hi i)
  have fm (i : Fin 5) : (∫ t, f i t ∂circleMeasure) = 2*π*log (max ‖d‖ ‖u i‖) := by
    simpa only [f,norm_neg,max_comm ‖u i‖ ‖d‖] using linear_mean (hi i)
  have eq (t : ℝ) : log (quotient a b d u t) = (2:ℝ)*log ‖a+b*arc 1 t‖ - ∑ i, f i t := by
    rw [quotient,log_div (pow_pos (hn t) 2).ne' (hd t).ne',log_pow,
      log_prod _ _ (fun i _ => (hn' i t).ne')]
    norm_num [f]
  simp_rw [eq]
  rw [integral_sub ((linear_int h).const_mul 2) (integrable_finset_sum _ fi),
    integral_const_mul,linear_mean h,integral_finset_sum _ fi,
    log_div (pow_pos hm 2).ne' (Finset.prod_pos fun i _ => ht' i).ne',
    log_pow,log_prod _ _ (fun i _ => (ht' i).ne')]
  simp_rw [fm]
  rw [← Finset.mul_sum]
  push_cast
  ring

#print axioms arithmetic_mean
#print axioms quotient_mean
end
end Bolza.Column
