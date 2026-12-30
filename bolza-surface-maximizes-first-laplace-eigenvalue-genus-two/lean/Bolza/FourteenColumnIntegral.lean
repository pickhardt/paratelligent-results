import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The two radial moments of the monic Gram form.  A chosen root
of modulus at most s gives the improved denominator on the unit disk.
The exterior is integrated to infinity, with exponents -4 and -2. -/
namespace Bolza.Column
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000

private theorem radial_power {a b L : ℝ} (hab : a ≤ b) (k : ℕ)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc a b))
    (hp : ∀ᵐ r ∂volume.restrict (Ioc a b), L * r^k ≤ f r) :
    L * ((b^(k+1) - a^(k+1)) / ((k:ℝ)+1)) ≤ ∫ r in Ioc a b, f r := by
  have h : IntegrableOn (fun r : ℝ => L * r^k) (Ioc a b) :=
    (continuous_const.mul (continuous_id.pow k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have w := integral_mono_ae h hf hp
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, integral_pow] at w
  exact w

private theorem exterior {A : ℝ} {n m : ℕ} (hn : n+m = 4) (hm : 1 < m)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 1))
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), A * r^(n+1) ≤ f r * r^5) :
    A * (1 / ((m:ℝ)-1)) ≤ ∫ r in Ioi (1:ℝ), f r := by
  have hm' : -(m:ℝ) < -1 := neg_lt_neg (by exact_mod_cast hm)
  have im := integrableOn_Ioi_rpow_of_lt hm' (by norm_num : (0:ℝ)<1)
  have le : (∫ r in Ioi (1:ℝ), A * r^(-(m:ℝ))) ≤ ∫ r in Ioi (1:ℝ), f r := by
    apply integral_mono_ae (im.const_mul A) hf
    filter_upwards [hp,ae_restrict_mem measurableSet_Ioi] with r hr hs
    have h : 0 < r := lt_trans zero_lt_one hs
    change A * r^(-(m:ℝ)) ≤ f r
    rw [Real.rpow_neg h.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos h m)).mpr
    apply le_of_mul_le_mul_right _ (pow_pos h (n+1))
    rwa [mul_assoc,← pow_add,show m + (n+1) = 5 by omega]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hm' zero_lt_one, Real.one_rpow,
    show (-1:ℝ) / (-(m:ℝ)+1) = 1/((m:ℝ)-1) by rw [show -(m:ℝ)+1 = -((m:ℝ)-1) by ring, neg_div_neg_eq]] at le
  exact le

theorem moments {s A : ℝ} (hs : 0 < s) (hs' : s ≤ 1) {n m : ℕ}
    (hn : n + m = 4) (hm : 1 < m)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), A * r^(n+1) ≤ f r * ((max r 1)^4 * max r s)) :
    (A/s) * (s^(n+2) / ((n:ℝ)+2)) + A * ((1-s^(n+1)) / ((n:ℝ)+1)) +
      A * (1/((m:ℝ)-1)) ≤ ∫ r in Ioi (0:ℝ), f r := by
  have hu : Ioc (0:ℝ) s ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hv : Ioc s 1 ⊆ Ioi 0 := fun _ h => hs.trans h.1
  have hw : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have u := hf.mono_set hu
  have v := hf.mono_set hv
  have w := hf.mono_set hw
  have u' : ∀ᵐ r ∂volume.restrict (Ioc 0 s), (A/s) * r^(n+1) ≤ f r := by
    filter_upwards [ae_mono (Measure.restrict_mono hu le_rfl) hp,
      ae_restrict_mem measurableSet_Ioc] with r h e
    rw [max_eq_right (e.2.trans hs'),max_eq_right e.2,one_pow,one_mul] at h
    rwa [div_mul_eq_mul_div, div_le_iff₀ hs]
  have v' : ∀ᵐ r ∂volume.restrict (Ioc s 1), A * r^n ≤ f r := by
    filter_upwards [ae_mono (Measure.restrict_mono hv le_rfl) hp,
      ae_restrict_mem measurableSet_Ioc] with r h e
    rw [max_eq_right e.2,max_eq_left e.1.le,one_pow,one_mul,pow_succ, ←mul_assoc] at h
    exact le_of_mul_le_mul_right h (hs.trans e.1)
  have w' : ∀ᵐ r ∂volume.restrict (Ioi (1:ℝ)), A * r^(n+1) ≤ f r * r^5 := by
    filter_upwards [ae_mono (Measure.restrict_mono hw le_rfl) hp,
      ae_restrict_mem measurableSet_Ioi] with r h e
    have he : 1 ≤ r := le_of_lt e
    rwa [max_eq_left he,max_eq_left (hs'.trans he), ←pow_succ] at h
  have h₁ := radial_power hs.le _ u u'
  have h₂ := radial_power hs' _ v v'
  have h₃ := exterior hn hm w w'
  rw [zero_pow (by omega : n + 1 + 1 ≠ 0), sub_zero, Nat.cast_add, Nat.cast_one,
    add_assoc (n:ℝ),one_add_one_eq_two] at h₁
  rw [one_pow] at h₂
  have hw' : IntegrableOn f (Ioc 0 1) := hf.mono_set Ioc_subset_Ioi_self
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1),setIntegral_union
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hw' w,← Ioc_union_Ioc_eq_Ioc hs.le hs',
    setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))) measurableSet_Ioc u v]
  exact add_le_add (add_le_add h₁ h₂) h₃

#print axioms moments
end
end Bolza.Column
