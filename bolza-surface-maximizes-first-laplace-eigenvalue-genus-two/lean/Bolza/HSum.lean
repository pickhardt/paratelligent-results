import HTransition

/-! Normalization and reduction of the complex sum. -/
namespace Bolza.Quasi.Weight
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000

theorem normalized (a : Fin 6 → ℝ) (v : Fin 6 → ℂ) (t : ℂ) :
    t * (4 * star ((∑ j, a j • v j) / ((∑ j, a j : ℝ) : ℂ))) =
    4 * ((∑ j, (a j : ℂ) * (t * star (v j))) / ((∑ j, a j : ℝ) : ℂ)) := by
  simp only [Complex.star_def,Complex.real_smul,map_div₀,map_sum,map_mul,Complex.conj_ofReal]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,mul_left_comm,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem reduce_complex (a : Fin 6 → ℝ) (b l r : Fin 6)
    (h : ∀ v : Fin 6 → ℝ, ∑ j, a j * v j = a b * v b + (a l * v l + a r * v r))
    (v : Fin 6 → ℂ) :
    ∑ j, (a j : ℂ) * v j = (a b : ℂ) * v b + ((a l : ℂ) * v l + (a r : ℂ) * v r) := by
  apply Complex.ext
  · simpa only [Complex.re_sum,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      h (fun j => (v j).re)
  · simpa only [Complex.im_sum,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using
      h (fun j => (v j).im)

theorem twice {F : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ), F z) :
    ∀ᶠ z in 𝓝 (0:ℂ), F (2*z) :=
  (show Tendsto (fun z : ℂ => 2*z) (𝓝 0) (𝓝 0) by
    simpa only [mul_zero] using
      (continuousAt_const.mul (continuousAt_id' _) : ContinuousAt (fun z : ℂ => 2*z) 0).tendsto).eventually h

end
end Bolza.Quasi.Weight
