import ProjRawGrad
import ProjFirst
import ProjAux
import MomentValue

/-! # The two gradient families on the spectral surface

Every component is a derivative of a specified scalar function.
The raw fields are piecewise smooth. The corrected triple comes
from the first eigenspace and the corrected pair uses the glued trial
functions without projection.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

/-- Regularity of the chosen scalar representatives on the interiors
of the polynomial patches, together with measurable chart evaluations. -/
structure Patches (q : Realization ν p charts) : Prop where
  meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z
  t : ∀ i, q.trials.t.Regular i
  e : ∀ i, q.trials.e.Regular i

namespace Patches
variable (a : Patches q) (c : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

def rawT (i : Fin 3) := q.trials.t.rawGrad q.res i a.meas (a.t i) Cub.actual.f
def rawE (i : Fin 2) := q.trials.e.rawGrad q.res i a.meas (a.e i) Cub.actual.h

include a in
theorem first_meas (i : Fin 3) :
    AEStronglyMeasurable (fun x => star (grad p (q.firstRep c iso i) x)) (area ν) :=
  q.res.calculus.grad_star_ae_local a.meas (q.firstRep_smooth c iso i)

include a in
omit [CompactSpace X] in
theorem pair_meas (i : Fin 2) :
    AEStronglyMeasurable (fun x => star (grad p (q.trials.e.f i) x)) (area ν) :=
  q.res.calculus.grad_star_ae_local a.meas (q.trials.e.smooth i)

def firstT (i : Fin 3) := q.projectedGradient c iso i (a.first_meas c iso i)
def gluedE (i : Fin 2) := q.trials.e.unitGrad q.res i (a.pair_meas i)

theorem rawT_ae (i : Fin 3) : (a.rawT i : X → ℂ) =ᵐ[area ν]
    fun x => Cub.actual.f⁻¹ • star (grad p (q.trials.t.raw i) x) :=
  q.trials.t.rawGrad_ae q.res i a.meas (a.t i) _
theorem rawE_ae (i : Fin 2) : (a.rawE i : X → ℂ) =ᵐ[area ν]
    fun x => Cub.actual.h⁻¹ • star (grad p (q.trials.e.raw i) x) :=
  q.trials.e.rawGrad_ae q.res i a.meas (a.e i) _
theorem firstT_ae (i : Fin 3) : (a.firstT c iso i : X → ℂ) =ᵐ[area ν]
    fun x => star (grad p (q.firstRep c iso i) x) :=
  q.projectedGradient_ae c iso i _
theorem gluedE_ae (i : Fin 2) : (a.gluedE i : X → ℂ) =ᵐ[area ν]
    fun x => ‖q.trials.e.function q.res i‖⁻¹ • star (grad p (q.trials.e.f i) x) :=
  q.trials.e.unitGrad_ae q.res i _

/-- The raw norm is obtained later from the unweighted energy trace. -/
theorem first_error (i : Fin 3) (norm : ‖a.rawT i‖ ≤ 1.97) :
    ‖a.firstT c iso i - a.rawT i‖ ≤ allowance.f := by
  have hm := q.res.calculus.grad_star_ae_local a.meas (q.trials.t.smooth i)
  have low : 0.39 ≤ Cub.actual.f := by linarith only [Cub.actual.norms.1.1]
  have matchT := q.trials.t.pieceGradient q.res i a.meas (a.t i) Cub.actual.f
    c.center (by linarith only [low])
  exact q.first_close c iso i (a.first_meas c iso i) (a.rawT i)
    (q.trials.t.unitGrad q.res i hm) (q.trials.t.unitGrad_ae q.res i hm)
    (q.trials.t.unitGrad_close q.res i hm (area_volume ν) c.center _ _
      low (q.scalar_raw_norm c i) (by linarith only [norm]) matchT)

include c in
theorem pair_error (i : Fin 2) (norm : ‖a.rawE i‖ ≤ 2.9) :
    ‖a.gluedE i - a.rawE i‖ ≤ allowance.e :=
  q.aux_gradient_close c i (a.pair_meas i) (a.rawE i) norm
    (q.trials.e.pieceGradient q.res i a.meas (a.e i) Cub.actual.h c.center
      (by linarith only [Cub.actual.norms.2.1.1]))

#print axioms first_error
#print axioms pair_error
end Patches
end
end Bolza.Quasi.Surface
