import MomentPartners

/-! # Integral expressions for both cubic contractions

The signed contraction uses three entries of the same trilinear
pairing. For the mixed contraction the coefficient rows are combined
in L² before passage to pointwise representatives. -/
namespace Bolza.Moment.Data
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (d : Data μ) (o : d.Orth) (v : Scalars μ)

private theorem integral_three (a b c : X → ℝ) (ha : Integrable a μ)
    (hb : Integrable b μ) (hc : Integrable c μ) :
    Integrable (fun x => (a x + b x - c x) / 3) μ ∧
    ((∫ x, a x ∂μ) + (∫ x, b x ∂μ) - (∫ x, c x ∂μ)) / 3 =
      ∫ x, (a x + b x - c x) / 3 ∂μ := by
  refine ⟨((ha.add hb).sub hc).div_const _,?_⟩
  have hab : Integrable (fun x => a x + b x) μ := ha.add hb
  rw [← integral_add ha hb,← integral_sub hab hc,integral_div]

theorem signed_integral : Integrable (fun x => (d.raw v x).signed) μ ∧
    (d.fields o v).signed false = ∫ x, (d.raw v x).signed ∂μ := by
  have h (i j k : Fin 3) := varInt μ (d.plus i).poly (d.g j).poly (d.g k).poly
  exact integral_three _ _ _ (h 2 0 1) (h 0 1 2) (h 1 2 0)

private theorem mixed_entry (a : Lp ℂ ⊤ μ) (b c e : Lp ℂ 2 μ) (r s : ℝ) :
    Integrable (fun x => variation (a x) (b x) (r • c x + s • e x)) μ ∧
    (varPair μ).apply a b (r • c + s • e) =
      ∫ x, variation (a x) (b x) (r • c x + s • e x) ∂μ := by
  have t : (fun x => variation (a x) (b x) ((r • c + s • e) x)) =ᵐ[μ]
      fun x => variation (a x) (b x) (r • c x + s • e x) := by
    filter_upwards [Lp.coeFn_add (r • c) (s • e),Lp.coeFn_smul r c,Lp.coeFn_smul s e]
      with x h f g
    simp only [h,Pi.add_apply,f,g,Pi.smul_apply]
  exact ⟨(varInt μ _ _ _).congr t,integral_congr_ae t⟩

private theorem integral_three_mix (a b c : X → ℝ) (p q r : ℝ)
    (ha : Integrable a μ ∧ p = ∫ x, a x ∂μ)
    (hb : Integrable b μ ∧ q = ∫ x, b x ∂μ)
    (hc : Integrable c μ ∧ r = ∫ x, c x ∂μ) :
    Integrable (fun x => a x + b x + c x) μ ∧
    p + q + r = ∫ x, a x + b x + c x ∂μ := by
  refine ⟨(ha.1.add hb.1).add hc.1,?_⟩
  have hab : Integrable (fun x => a x + b x) μ := ha.1.add hb.1
  rw [ha.2,hb.2,hc.2,← integral_add ha.1 hb.1,← integral_add hab hc.1]

theorem coupling_integral : Integrable (fun x => (d.raw v x).coupling) μ ∧
    (d.fields o v).coupling false = ∫ x, (d.raw v x).coupling ∂μ := by
  have h (i : Fin 3) := mixed_entry (d.minus i).poly (d.g i).poly (d.h 0).poly (d.h 1).poly
  have ht := h 2 0 1
  rw [zero_smul,one_smul,zero_add] at ht
  simp only [zero_smul,one_smul,zero_add] at ht
  change _ ∧
    (varPair μ).apply (d.minus 0).poly (d.g 0).poly
        ((-Real.sqrt 3 / 2 : ℝ) • (d.h 0).poly + (-(1:ℝ)/2) • (d.h 1).poly) +
    (varPair μ).apply (d.minus 1).poly (d.g 1).poly
        ((-Real.sqrt 3 / 2 : ℝ) • (d.h 0).poly + ((1:ℝ)/2) • (d.h 1).poly) +
    (varPair μ).apply (d.minus 2).poly (d.g 2).poly
        ((0:ℝ) • (d.h 0).poly + (1:ℝ) • (d.h 1).poly) = _
  rw [zero_smul,one_smul,zero_add]
  exact integral_three_mix _ _ _ _ _ _
    (h 0 (-Real.sqrt 3/2) (-(1:ℝ)/2)) (h 1 (-Real.sqrt 3/2) ((1:ℝ)/2)) ht

#print axioms signed_integral
#print axioms coupling_integral
end
end Bolza.Moment.Data
