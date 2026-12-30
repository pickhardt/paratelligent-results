import HScalarIdentity
import HScalarIntegrate

/-! # The angular Poisson identity

The angular second derivative integrates to zero by periodicity.
The same observation for the linearized circle gives zero first radial
derivative at the center. -/
namespace Bolza.Quasi.Surface
open Filter Topology Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace PolarDisk
variable {f g : ℂ → ℝ} (law : DiskEquation f g)

private theorem zero_slope (f : ℂ → ℝ) : avg (slope f 0) = 0 := by
  let L := fderiv ℝ f 0
  let F (θ : ℝ) := L ((-K 0) • J θ)
  have d (θ : ℝ) : HasDerivAt F (slope f 0 θ) θ := by
    have e := L.hasFDerivAt.comp_hasDerivAt θ ((dJ θ).const_smul (-K 0))
    have z : P 0 θ = 0 := by simp [P,R]
    rw [slope,z]
    rw [neg_smul,smul_neg,neg_neg] at e
    exact e
  have cont : Continuous (slope f 0) := by
    have k : slope f 0 = fun θ => L (K 0 • E θ) := by
      funext θ
      simp only [slope,P,R,sinh_zero,zero_div,zero_smul,L]
    rw [k]
    exact L.continuous.comp (continuous_const.smul cE)
  apply avg_period d cont
  unfold F
  rw [Jperiod]

private theorem slice {F : ℝ → ℝ → ℝ} (c : Continuous (Function.uncurry F)) (t : ℝ) :
    Continuous (F t) :=
  c.comp (show Continuous (fun x : ℝ => (t,x)) from continuous_const.prodMk continuous_id)

include law

theorem turn_cancel (t : ℝ) : avg (turn2 f t) = 0 := by
  apply avg_period (d_tang law t) (c_turn2 law t)
  rw [tang,Pperiod,Jperiod]
  rfl

theorem mean_poisson : ∃ w, RadialPoisson (radialAverage f) (radialAverage g) w := by
  let w (t : ℝ) := avg (slope f t)
  have s (t : ℝ) : Continuous (slope f t) :=
    slice (F:=slope f) (c_slope law) t
  have a (t : ℝ) : Continuous (accel f t) :=
    slice (F:=accel f) (c_accel law) t
  have der (t : ℝ) : HasDerivAt w (avg (accel f t)) t :=
    avg_deriv (F:=slope f) (D:=accel f) s (c_accel law) (d_slope law) t
  refine ⟨w,zero_slope f,?_,?_,fun t _ => (der t).continuousAt.continuousWithinAt⟩
  · intro t _
    rw [show radialAverage f = fun y => avg (value f y) from funext (signed_avg f)]
    exact avg_deriv (F:=value f) (D:=slope f) (c_value law) (c_slope law) (d_value law) t
  · intro t ht
    have e := linear_avg (a t) (s t) (c_turn2 law t)
      (g:=value g t) (polar_eq law ht.1) (turn_cancel law t)
    have m := der t
    rw [e] at m
    rw [signed_avg]
    exact m

end PolarDisk

theorem disk_poisson : DiskPoissonLaw := fun _ _ h => PolarDisk.mean_poisson h

theorem Realization.classical_estimates {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {ν : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure ν]
    {p : X → ℂ → X} {charts : ∀ x, Disk.Chart ν (p x)}
    (u : Realization ν p charts) (c : Tube.Centered p) :
    Nonempty (SphericalMean p (u.res.lam 0)) ∧ Green.SobolevEstimate (area ν) p :=
  u.classical_of_poisson c disk_poisson

#print axioms disk_poisson
#print axioms Realization.classical_estimates
end
end Bolza.Quasi.Surface
