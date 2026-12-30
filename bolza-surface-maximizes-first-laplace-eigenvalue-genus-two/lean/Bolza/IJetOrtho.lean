import IJetIntegral
import IScalarSpectral
import EighteenSphereBasis

/-! Polarization of the two-dimensional normalization. The constant mode of
the spectral expansion pairs the first and third indices. -/
namespace Bolza.Crossing.Moment
open ChartTensor MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 13000
variable {Y : Geo.Quintic} {μ : Measure Y.Curve} [IsFiniteMeasure μ]
    {P : JetPair μ} (h : Stereo.IsometricPair P) (b : Bounded P)
include h b

theorem orthogonal : dot μ (P.u 0 0) (P.u 1 0) = 0 := by
  obtain ⟨u,hu⟩ := Geo.RealL2.of_memLp ((b 0 0).mono_exponent (by exact le_top : (2:ENNReal) ≤ ⊤))
  obtain ⟨v,hv⟩ := Geo.RealL2.of_memLp ((b 1 0).mono_exponent (by exact le_top : (2:ENNReal) ≤ ⊤))
  have iso (t : ℂ) : ‖u + t • v‖ ^ 2 = 1 + ‖t‖^2 := by
    rw [← Geo.RealL2.norm]
    have q := (h (vec 1 t)).symm
    simp only [mass,both,square,contract,liftAt,vec,id_eq,if_true,Bool.false_eq_true,if_false,
      norm_one,one_pow,mul_one] at q
    refine Eq.trans ?_ q
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u (t • v),Lp.coeFn_smul t v,hu,hv] with x ha hs hx hy
    rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hx,hy,mul_comm t]
  rw [dot_flip,← dot_ae hv hu,inner_eq_sum_norm_sq_div_four]
  have one := iso 1
  rw [one_smul] at one
  have neg := iso (-1)
  rw [neg_one_smul,← sub_eq_add_neg] at neg
  have im := iso (-RCLike.I)
  rw [neg_smul,← sub_eq_add_neg] at im
  simp only [← RCLike.ofReal_pow,one,neg,im,iso RCLike.I,norm_neg,sub_self,zero_mul,
    add_zero,zero_div,star_zero]

omit b [IsFiniteMeasure μ] in
theorem norm_one_form (a : Fin 2) : dot μ (P.u a 0) (P.u a 0) = 1 := by
  simp only [dot,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    integral_complex_ofReal,h.normalized,Complex.ofReal_one]

theorem dot_jet (a c : Fin 2) :
    dot μ (P.u a 0) (P.u c 0) = if a = c then 1 else 0 := by
  have rev : dot μ (P.u 1 0) (P.u 0 0) = 0 := by
    rw [dot_flip,orthogonal h b,star_zero]
  fin_cases a <;> fin_cases c <;>
    simp [norm_one_form h,orthogonal h b,rev]

#print axioms dot_jet
end
end Bolza.Crossing.Moment
