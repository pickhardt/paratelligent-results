import WBochnerTests
import WNormDirections

/-! # The quarter turn in the weak harmonic space

Multiplication of the test coefficient by -i multiplies its adjoint
in the Beltrami frame by i. Hence the weak kernel is stable under -i.
This supplies the second half of the real basis from the first. -/
namespace Bolza.Lowering.DiskTests
open MeasureTheory Poincare
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (s : DiskTests μ)

/-- Closure of the test chart system under a constant phase. -/
def Rotates : Prop :=
  ∀ t : s.tests, ∃ r : s.tests, ∀ᵐ x ∂μ,
    s.chart r x = fun z => -Complex.I * s.chart t x z

private theorem rotate_raised {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0) :
    raised (fun z => -Complex.I * f z) = Complex.I * raised f := by
  have k : adj2 (fun z => -Complex.I * f z) 0 / 4 = -Complex.I * (adj2 f 0 / 4) := by
    simp only [adj2,D,fderiv_const_mul hf,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [raised,k,star_mul',star_neg,Complex.star_def,Complex.conj_I,neg_neg,raised]
  rfl

private theorem rotate_inner (u v : Lp ℂ 2 μ) :
    ⟪(-Complex.I) • u, v⟫_ℝ = ⟪u, Complex.I • v⟫_ℝ := by
  have z (w : Lp ℂ 2 μ) : ‖Complex.I • w‖ = ‖w‖ := by
    rw [norm_smul,Complex.norm_I,one_mul]
  have k : ‖(-Complex.I) • u + v‖ = ‖u + Complex.I • v‖ := by
    rw [← z ((-Complex.I) • u + v),smul_add,smul_smul,mul_neg,Complex.I_mul_I,
      neg_neg,one_smul]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,k,z,
    norm_smul,norm_neg,Complex.norm_I,one_mul]

theorem harmonic_turn (rot : s.Rotates) {u : Lp ℂ 2 μ} (hu : u ∈ s.toLowering.harmonic) :
    (-Complex.I) • u ∈ s.toLowering.harmonic := by
  rw [s.toLowering.harmonic_iff] at hu ⊢
  intro t
  obtain ⟨r,hr⟩ := rot t
  have e : Complex.I • s.toLowering.adj t = s.toLowering.adj r := by
    change Complex.I • s.adjValue t = s.adjValue r
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul Complex.I (s.adjValue t),s.adjValue_ae t,
      s.adjValue_ae r,s.smooth t,hr] with x h a b j q
    rw [h,Pi.smul_apply,a,b,q,smul_eq_mul,rotate_raised (j.1.differentiableAt (by norm_num))]
  rw [rotate_inner,e,hu r,inner_zero_left,inner_zero_left]

theorem directions (rot : s.Rotates) (rank : Module.finrank ℝ s.toLowering.harmonic = 6)
    {v : Fin 3 → Lp ℂ 2 μ} (hv : Orthonormal ℂ v) (h : ∀ i, v i ∈ s.toLowering.harmonic)
    (f : Fin 3 → X → ℂ) (rep : ∀ i, (v i : X → ℂ) =ᵐ[μ] f i)
    (u : Lp ℂ 2 μ) (hu : u ∈ s.toLowering.harmonic) :
    ∃ a b : First.V, ‖u‖^2 = First.sq a + First.sq b ∧
      (u : X → ℂ) =ᵐ[μ] fun x => ∑ i, ((b i : ℂ) - (a i : ℂ) * Complex.I) * f i x :=
  Quasi.Weight.directions hv s.toLowering.harmonic rank h
    (fun i => s.harmonic_turn rot (h i)) f rep u hu

#print axioms harmonic_turn
#print axioms directions
end
end Bolza.Lowering.DiskTests
