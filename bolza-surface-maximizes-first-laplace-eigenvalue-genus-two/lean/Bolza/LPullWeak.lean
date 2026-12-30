import LPair
import LTransport

/-! # The distributional equation in one fixed disk

In an embedded chart the test has raised component θ ∂bar ψ.
Orthogonality to the raised tests gives the planar weak equation
for the conjugate of the field times the rotation and the density.
-/
namespace Bolza.WeakRank
open MeasureTheory Set Filter Complex Poincare Lowering
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 21000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
   {p : ℂ → X} {S : Set X} {θ : ℂ → ℂ}

def coefficient (p : ℂ → X) (θ : ℂ → ℂ) (u : X → ℂ) : ℂ → ℂ :=
  patch.indicator fun z => θ z * (density z • conj (u (p z)))

omit [MeasurableSpace X] in
theorem mag {u : X → ℂ} (unit : ∀ z ∈ patch, ‖θ z‖ = 1) (z : ℂ) (hz : z ∈ patch) :
    ‖coefficient p θ u z‖ = density z * ‖u (p z)‖ := by
  rw [coefficient,indicator_of_mem hz,norm_mul,unit z hz,one_mul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (density_pos hz),norm_conj]

omit [MeasurableSpace X] in
theorem zero_out {u : X → ℂ} (z : ℂ) (hz : z ∉ patch) :
    coefficient p θ u z = 0 := indicator_of_not_mem hz _

variable {u : Lp ℂ 2 (vol ν)}

theorem coeff_int [IsFiniteMeasure (vol ν)] (hp : ReadsArea ν p S)
    (meas : Measurable (patch.indicator θ)) (unit : ∀ z ∈ patch, ‖θ z‖ = 1) :
    Integrable (coefficient p θ u) := by
  have a : Integrable (fun y => conj (u y)) (vol ν) := by
    have hi : Integrable (u : X → ℂ) (vol ν) := (Lp.memLp u).integrable (by norm_num)
    apply hi.mono (continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    exact Eventually.of_forall fun y => (norm_conj _).le
  have b : ∃ C, ∀ z, ‖patch.indicator θ z‖ ≤ C := by
    refine ⟨1, fun z => ?_⟩
    by_cases hz : z ∈ patch
    · rw [indicator_of_mem hz,unit z hz]
    · rw [indicator_of_not_mem hz,norm_zero]; exact zero_le_one
  apply ((read hp a).1.bdd_mul meas.aestronglyMeasurable b).congr
  filter_upwards with z
  by_cases hz : z ∈ patch
  · simp only [coefficient,indicator_of_mem hz]
  · simp only [coefficient,indicator_of_not_mem hz,zero_mul]

def Supplies (d : DiskTests (vol ν)) (p : ℂ → X) (S : Set X) (θ : ℂ → ℂ) : Prop :=
  ∀ ψ : ℂ → ℂ, (∀ z, ContDiffAt ℝ 2 ψ z) → (∀ z, 0.636 < ‖z‖ → ψ z = 0) →
    ∃ t : d.tests, (∀ z ∈ patch, raised (d.chart t (p z)) = θ z * D I ψ z) ∧
      ∀ y ∉ S, raised (d.chart t y) = 0

theorem planar (hp : ReadsArea ν p S) {d : DiskTests (vol ν)}
    (tests : Supplies d p S θ)
    (hu : u ∈ d.toLowering.harmonic) (turn : (-I) • u ∈ d.toLowering.harmonic)
    (ψ : ℂ → ℂ) (sm : ∀ z, ContDiffAt ℝ 2 ψ z) (supp : ∀ z, 0.636 < ‖z‖ → ψ z = 0) :
    (∫ z, D I ψ z * coefficient p θ u z) = 0 := by
  obtain ⟨t,local_eq,out⟩ := tests ψ sm supp
  obtain ⟨i,h⟩ := test_zero d hu turn t
  have e := (read hp i).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [out y hy,zero_mul]),
    h] at e
  apply Eq.trans _ e
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ patch
  · rw [coefficient,indicator_of_mem hz,indicator_of_mem hz,local_eq z hz,
      Complex.real_smul,Complex.real_smul]
    ring
  · rw [zero_out _ hz,mul_zero,indicator_of_not_mem hz]

#print axioms coeff_int
#print axioms planar
end
end Bolza.WeakRank
