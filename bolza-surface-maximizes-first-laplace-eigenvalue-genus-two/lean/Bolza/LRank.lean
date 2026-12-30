import LPullWeak
import LLocal
import LGlobalAE
import LUpper

/-! # The dimension estimate from the local testing property -/
namespace Bolza.WeakRank
open MeasureTheory Filter Topology Metric Set Lowering
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure (vol ν)]
    {d : DiskTests (vol ν)}

theorem local_bound {p : ℂ → X} {θ : ℂ → ℂ}
    (hp : ReadsArea ν p (p '' patch)) (meas : Measurable (patch.indicator θ))
    (unit : ∀ z ∈ patch, ‖θ z‖ = 1) (test : Supplies d p (p '' patch) θ)
    {u : Lp ℂ 2 (vol ν)} (hu : u ∈ d.toLowering.harmonic)
    (hi : (-Complex.I) • u ∈ d.toLowering.harmonic) :
    ∀ᵐ z : ℂ, ‖z‖ < 0.001 → ‖u (p z)‖^2 ≤ constant * ‖u‖^2 :=
  local_estimate hp (coeff_int (u:=u) hp meas unit) (mag unit) zero_out
    (planar hp test hu hi)

theorem rank_of_disks [TopologicalSpace X] [CompactSpace X] [IsProbabilityMeasure ν]
    {p : X → ℂ → X} (op : ∀ x, ∃ e : PartialHomeomorph ℂ X, 0 ∈ e.source ∧ ⇑e = p x)
    (center : ∀ x, p x 0 = x)
    (area : ∀ x s, MeasurableSet s → s ⊆ ball (0:ℂ) 1 → InjOn (p x) s →
      ν (p x '' s) = ∫⁻ z in s, probability z)
    (inj : ∀ x, InjOn (p x) patch)
    (preserve : ∀ x, ReadsArea ν (p x) (p x '' patch))
    (θ : X → ℂ → ℂ) (meas : ∀ x, Measurable (patch.indicator (θ x)))
    (unit : ∀ x z, z ∈ patch → ‖θ x z‖ = 1)
    (turn : ∀ u ∈ d.toLowering.harmonic, (-Complex.I) • u ∈ d.toLowering.harmonic)
    (test : ∀ x, Supplies d (p x) (p x '' patch) (θ x)) :
    Module.rank ℝ d.toLowering.harmonic ≤ 6 := by
  apply upper _ turn (C:=constant)
  · intro u hu
    exact global_ae (w:=probability) op center area inj (P:=fun y => ‖u y‖^2 ≤ constant * ‖u‖^2)
      (fun x => local_bound (preserve x) (meas x) (unit x) (test x) hu (turn u hu))
  · have mass_total : (vol ν).real univ = 4 * Real.pi := by
      simp [vol,Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi)]
    rw [mass_total]
    exact strict

#print axioms rank_of_disks
end
end Bolza.WeakRank
