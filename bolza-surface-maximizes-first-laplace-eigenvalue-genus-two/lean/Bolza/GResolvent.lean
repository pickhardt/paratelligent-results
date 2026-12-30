import GWeakResolvent
import GWeakRegular
import GTensorPhase
import GSplitMirror

/-! # The normalized scalar inverse on the central surface -/
namespace Bolza.Quasi.Surface
open MeasureTheory Green
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 470000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    (c : Tube.Centered p) (h : Patches q) (b : MirrorGerm p q.orbit.mirrors)
    (estimate : EllipticEstimate (area ν) p)

local notation "j" => ContinuousMap.toLp 2 (area ν) ℝ

include c h in
theorem mirror_axes (i : Fin 3) : AEStronglyMeasurable (b.phase i) (area ν) :=
  (Complex.continuous_conj.measurable.comp (b.axis_measurable c h.meas i)).aestronglyMeasurable

def centralInverse : Resolvent q :=
  Resolvent.ofGraph c (gradientGraph (area ν) p)
    (gradientGraph_elliptic q.res c.center h.meas estimate)
    (gradientGraph_mirrors b (mirror_axes c h b))

theorem centralInverse_apply (f : C(X,ℝ)) :
    j ((centralInverse c h b estimate).apply f) =
      (2:ℝ) • ((gradientGraph (area ν) p).solve (j f,0)).1 :=
  Resolvent.ofGraph_apply (q:=q) c _ _ _ f

#print axioms centralInverse
#print axioms centralInverse_apply
end
end Bolza.Quasi.Surface
