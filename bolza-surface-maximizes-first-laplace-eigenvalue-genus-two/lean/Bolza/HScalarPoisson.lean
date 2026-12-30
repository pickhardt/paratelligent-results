import HScalarClassical
import HScalarFlux

/-! # Both classical estimates from the angular Poisson equation

The input is now the local identity on one abstract Poincaré disk.
It mentions neither the surface nor its spectrum. The area comparison,
the global Sobolev constant and the common normalized spherical factor
are consequences.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Real Set MassField
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

/-- Angular integration of the polar Laplacian over a full turn. -/
def DiskPoissonLaw : Prop :=
  ∀ u v : ℂ → ℝ, DiskEquation u v →
    ∃ w, RadialPoisson (radialAverage u) (radialAverage v) w

theorem DiskPoissonLaw.eigen (law : DiskPoissonLaw) : DiskPolarEquation := by
  intro l f h
  obtain ⟨w,a⟩ := law _ _ h
  refine ⟨w,a.zero,a.du,?_,a.cw⟩
  intro s hs
  have e : radialAverage (fun z => l * f z) s = l * radialAverage f s := by
    unfold radialAverage Disk.average
    rw [intervalIntegral.integral_const_mul,mul_div_assoc]
  have d := a.dw s hs
  rwa [e,← neg_mul] at d

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}

theorem radial_budget (x : X) (ch : Disk.Chart ν (p x))
    (s : PeriodDisk.BolzaSystole p) (f : C(X,ℝ)) :
    RadialBudget (radialAverage (f ∘ p x)) ‖ContinuousMap.toLp 2 (area ν) ℝ f‖ := by
  obtain ⟨i,h⟩ := chart_polar s x ch (f^2)
  refine ⟨norm_nonneg _,radialAverage ((f^2 : C(X,ℝ)) ∘ p x),?_,i,?_⟩
  · intro r _
    let σ := roundMeasure (p x) (circleSq r)
    letI : IsProbabilityMeasure σ := round_probability _ _ ch.meas
    have one : areaInt σ ((1:C(X,ℝ))^2) = 1 := by
      rw [one_pow]
      change (∫ _ : X, (1:ℝ) ∂σ) = 1
      rw [integral_const,measureReal_univ_eq_one,one_smul]
    have k := cs σ f 1
    rw [mul_one,one,mul_one] at k
    unfold radialAverage
    rw [← round_average _ _ ch.meas f.continuous.measurable,
      ← round_average _ _ ch.meas (f^2 : C(X,ℝ)).continuous.measurable]
    exact k
  · have k := setIntegral_le_integral (s:=circleRegion p x) (MassField.int (area ν) (f^2))
      (Filter.Eventually.of_forall (fun z => by simp only [ContinuousMap.pow_apply]; exact sq_nonneg _))
    rw [← h] at k
    have le := k.trans_eq (Green.lp_integral_sq (area ν) f).symm
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*π)
    apply le.trans
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [Real.pi_gt_three])

theorem sobolev_of_poisson (c : Tube.Centered p) (ch : ∀ x, Disk.Chart ν (p x))
    (s : PeriodDisk.BolzaSystole p) (law : DiskPoissonLaw) :
    Green.SobolevEstimate (area ν) p := by
  have pos : 0 < 1 + (√(cosh 1 - 1))⁻¹ := by positivity
  refine ⟨_,pos,?_⟩
  intro u v hu hv
  refine (ContinuousMap.norm_le u ?_).mpr ?_
  · positivity
  intro x
  have eq : DiskEquation (u ∘ p x) (v ∘ p x) := by
    change DiskEquation (u ∘ p x) ((v : X → ℝ) ∘ p x)
    rw [show (v : X → ℝ) = lap p u from funext hv]
    exact hu.on_disk c x
  obtain ⟨w,h⟩ := law _ _ eq
  have b := h.center (radial_budget x (ch x) s u) (radial_budget x (ch x) s v)
  rw [radialAverage_zero,Function.comp_apply,c.center] at b
  exact b

theorem Realization.classical_of_poisson {charts : ∀ x, Disk.Chart ν (p x)}
    (u : Realization ν p charts) (c : Tube.Centered p) (law : DiskPoissonLaw) :
    Nonempty (SphericalMean p (u.res.lam 0)) ∧ Green.SobolevEstimate (area ν) p := by
  have positive : 0 < u.res.lam 0 := by
    rw [u.first]
    linarith only [(u.enclosure c).1]
  exact ⟨u.res.spherical_of_disk c positive law.eigen,sobolev_of_poisson c charts u.lengths law⟩

#print axioms DiskPoissonLaw.eigen
#print axioms radial_budget
#print axioms sobolev_of_poisson
#print axioms Realization.classical_of_poisson
end
end Bolza.Quasi.Surface
