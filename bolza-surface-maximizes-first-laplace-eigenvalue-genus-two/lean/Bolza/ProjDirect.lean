import ProjFields
import ProjResidual

/-! # The two gradient estimates

The individual raw norms follow from Green's identity and the
scalar residual. Neither estimate needs the Beltrami weights. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Deformation Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

theorem pair_allowance_upper : allowance.e ≤ 0.0000000149 := by
  let r := Real.sqrt (4*Real.pi)
  have hi : r ≤ 3.55 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_d2]⟩
  have pos : 0 < 0.39 - r * 0.00000000001 := by linarith only [hi]
  change (r * (100*0.00000000001+0.0000000006) + 3*(r*0.00000000001)) /
        (0.39 - r*0.00000000001) ≤ _
  rw [div_le_iff₀ pos]
  linarith only [hi]

namespace Patches
variable (a : Patches q) (c : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

include c in
theorem rawT_bound (i : Fin 3) : ‖a.rawT i‖ ≤ 1.97 := by
  have hm := q.res.calculus.grad_star_ae_local a.meas (q.trials.t.smooth i)
  have low : 0.39 ≤ Cub.actual.f := by linarith only [Cub.actual.norms.1.1]
  have hp := q.trials.t.pieceGradient q.res i a.meas (a.t i) Cub.actual.f c.center
    (by linarith only [low])
  have e := q.trials.t.raw_estimate q.res i hm (area_volume ν) c.center Cub.actual.f 1.96
    (a.rawT i) low (q.scalar_raw_norm c i) (by norm_num)
    (by norm_num [eigen,Family.idx,lT,scaleL]) hp
  linarith only [e]

include c in
theorem rawE_bound (i : Fin 2) : ‖a.rawE i‖ ≤ 2.9 := by
  have hm := q.res.calculus.grad_star_ae_local a.meas (q.trials.e.smooth i)
  have low : 0.39 ≤ Cub.actual.h := by linarith only [Cub.actual.norms.2.1.1]
  have hp := q.trials.e.pieceGradient q.res i a.meas (a.e i) Cub.actual.h c.center
    (by linarith only [low])
  have e := q.trials.e.raw_estimate q.res i hm (area_volume ν) c.center Cub.actual.h 2.89
    (a.rawE i) low (q.aux_raw_norm c i) (by norm_num)
    (by norm_num [eigen,Family.idx,lE,scaleL]) hp
  linarith only [e]

theorem projected (i : Fin 3) : ‖a.firstT c iso i - a.rawT i‖ ≤ allowance.f :=
  a.first_error c iso i (a.rawT_bound c i)

include c in
theorem auxiliary (i : Fin 2) : ‖a.gluedE i - a.rawE i‖ ≤ allowance.e :=
  a.pair_error c i (a.rawE_bound c i)

theorem gradient_estimates :
    (∀ i, ‖a.firstT c iso i - a.rawT i‖ ≤ 0.00000075) ∧
    (∀ i, ‖a.gluedE i - a.rawE i‖ ≤ 0.0000000149) :=
  ⟨fun i => (a.projected c iso i).trans Realization.allowance_upper,
    fun i => (a.auxiliary c i).trans pair_allowance_upper⟩

#print axioms rawT_bound
#print axioms rawE_bound
#print axioms gradient_estimates
end Patches
end
end Bolza.Quasi.Surface
