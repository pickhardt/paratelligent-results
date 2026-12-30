import JDivergeEnergy
import JTrig

/-! # Unboundedness of the ordered eigenvalues

Apply a putative uniform Rayleigh bound to sin(tφ) and cos(tφ)
for a normalized eigenfunction φ. Their L² masses sum to the area,
while their Dirichlet energies sum to t² times the eigenvalue.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : X → ℂ → X}

theorem Resolution.diverges (s : Resolution μ p) (c : Tube.Centered p) (h : 0 < s.lam 0) :
    Tendsto s.lam atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  by_cases a : ∃ i, B ≤ s.lam i
  · obtain ⟨i,hi⟩ := a
    exact (eventually_ge_atTop i).mono fun j hj => hi.trans (s.ordered hj)
  have upper : ∀ i, s.lam i ≤ B := fun i => le_of_not_ge fun k => a ⟨i,k⟩
  have e₀ : (∫ x, ‖grad p (s.φ 0) x‖^2 ∂μ) = s.lam 0 :=
    (s.integration μ).mode_energy 0
  have bound (t : ℝ) : t^2 * s.lam 0 ≤ B * μ.real Set.univ := by
    have hs := c2_sin (s.smooth 0) t
    have hc := c2_cos (s.smooth 0) t
    have ws := s.calculus.weak (ν:=μ) hs
    have wc := s.calculus.weak (ν:=μ) hc
    have q := add_le_add (s.energy_le upper hs) (s.energy_le upper hc)
    rw [← integral_add ws.energy wc.energy,← mul_add,← integral_add ws.square wc.square] at q
    simpa only [grad_trig c (s.smooth 0),Real.sin_sq_add_cos_sq,integral_const_mul,
      e₀,integral_const,smul_eq_mul,mul_one] using q
  let u := B * μ.real Set.univ / s.lam 0
  have too_small : (u + 1)^2 ≤ u := (le_div_iff₀ h).mpr (bound (u + 1))
  exfalso
  nlinarith [sq_nonneg (u + 1/2)]

#print axioms Resolution.diverges
end
end Bolza.Quasi.Surface
