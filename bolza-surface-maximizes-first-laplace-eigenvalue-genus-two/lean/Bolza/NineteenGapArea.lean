import EighteenModes
import SeventeenRayleigh

/-! # The constant mode and the two area conventions

The variational quotient uses probability area ν. The eigenfunctions
are orthonormal for the ordinary hyperbolic area μ of mass 4π.
Removing the constant coefficient gives exactly the variance in ν
times 4π. -/
namespace Bolza.Quasi
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X]

/-- A weak eigenfunction identity on the precise test domain of
`Tube.firstGap`. The scalar pairing of derivatives is intrinsic even
when a continuous global orthonormal frame is unavailable. -/
structure Integration (ν μ : Measure X) (p : X → ℂ → X)
    (b : Spectrum (Lp ℝ 2 μ)) (lam : ℕ → ℝ) where
  constant : (b.fn 0 : X → ℝ) =ᵐ[μ] fun _ => (Real.sqrt (4*Real.pi))⁻¹
  φ : ℕ → X → ℝ
  dφ : ℕ → X → ℂ
  version : ∀ i, (b.fn (i+1) : X → ℝ) =ᵐ[μ] φ i
  smooth : ∀ i, Tube.COne (Tube.scaled p) (φ i) (dφ i)
  int : ∀ i, Integrable (φ i) ν
  square : ∀ i, Integrable (fun x => (φ i x)^2) ν
  energy : ∀ i, Integrable (fun x => ‖dφ i x‖^2) ν
  green : ∀ i (f : X → ℝ) (g : X → ℂ), Tube.COne (Tube.scaled p) f g →
    Integrable f ν → Integrable (fun x => f x^2) ν → Integrable (fun x => ‖g x‖^2) ν →
    Integrable (fun x => ⟪dφ i x,g x⟫_ℝ) μ ∧
    (∫ x, ⟪dφ i x,g x⟫_ℝ ∂μ) = lam i * (∫ x, φ i x * f x ∂μ)

namespace Integration
variable {ν μ : Measure X} {p : X → ℂ → X} {b : Spectrum (Lp ℝ 2 μ)} {lam : ℕ → ℝ}
    (d : Integration ν μ p b lam)

theorem pairing {u v : Lp ℝ 2 μ} {f g : X → ℝ}
    (hu : (u : X → ℝ) =ᵐ[μ] f) (hv : (v : X → ℝ) =ᵐ[μ] g) :
    ⟪u,v⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rw [hx,hy,RCLike.inner_apply']
  simp

theorem scale (area : μ = ENNReal.ofReal (4*Real.pi) • ν) (f : X → ℝ) :
    (∫ x, f x ∂μ) = (4*Real.pi) * ∫ x, f x ∂ν := by
  rw [area,integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

include d in
theorem variance (area : μ = ENNReal.ofReal (4*Real.pi) • ν)
    {v : Lp ℝ 2 μ} {f : X → ℝ} (hv : (v : X → ℝ) =ᵐ[μ] f) :
    ‖v‖^2 - ⟪b.fn 0,v⟫_ℝ^2 =
      4*Real.pi * ((∫ x, f x^2 ∂ν) - (∫ x, f x ∂ν)^2) := by
  have c : ((Real.sqrt (4*Real.pi))⁻¹)^2 * (4*Real.pi) = 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]
  rw [← real_inner_self_eq_norm_sq, pairing hv hv, pairing d.constant hv,
      integral_const_mul, scale area, scale area]
  simp only [← pow_two]
  linarith only [congrArg (fun y : ℝ => y*(4*Real.pi)*(∫ x, f x ∂ν)^2) c]

theorem gram (i j : ℕ) :
    Integrable (fun x => ⟪d.dφ i x,d.dφ j x⟫_ℝ) μ ∧
    (∫ x, ⟪d.dφ i x,d.dφ j x⟫_ℝ ∂μ) = if i = j then lam i else 0 := by
  obtain ⟨it,h⟩ := d.green i _ _ (d.smooth j) (d.int j) (d.square j) (d.energy j)
  refine ⟨it,?_⟩
  rw [h,← pairing (d.version i) (d.version j),orthonormal_iff_ite.mp b.orthogonal]
  simp [mul_ite]

theorem mode_energy (i : ℕ) : (∫ x, ‖d.dφ i x‖^2 ∂μ) = lam i := by
  simpa only [real_inner_self_eq_norm_sq, if_true] using (d.gram i i).2

#print axioms gram
#print axioms variance
end Integration
end
end Bolza.Quasi
