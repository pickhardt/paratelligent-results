import WLocal
import WCarryGap
import WCarry

/-! # Comparing a target with a different underlying point set

Pull back its probability measure and its actual centered charts. Both
the differentiability tests and the variational infimum are transported
by the marking. No equality of eigenvalues is supplied by the caller. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

namespace Quadratics.ChartData
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {c : Tube.Centered p} (a : ChartData q b c Q) (h : Patches q)
    (s : SectorScalars q) (l : SixDisks q) (y : Q)
    {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {τ : Measure Y} [IsProbabilityMeasure τ] {u : Y → ℂ → Y} (e : X ≃ₜ Y)

omit [T2Space X] [CompactSpace X] in
theorem preserves (τ : Measure Y) :
    MeasurePreserving e (τ.comap e.toMeasurableEquiv) τ := by
  refine ⟨e.measurable,?_⟩
  rw [← MeasurableEquiv.map_symm]
  exact e.toMeasurableEquiv.symm.map_symm_map (μ:=τ)

omit [T2Space X] [CompactSpace X] in
theorem first_gap (τ : Measure Y) (u : Y → ℂ → Y) :
    Tube.firstGap (τ.comap e.toMeasurableEquiv) (transported e u) = Tube.firstGap τ u :=
  Tube.marked_gap e.toMeasurableEquiv (preserves e τ)
    (fun x z => e.apply_symm_apply (u (e x) z))

variable (g : ConformalChange (area ν) (τ.comap e.toMeasurableEquiv) (a.model.eval y))
    (ch : Change p (transported e u) (a.model.eval y) g.u) (target : Calculus τ u)
    (ht : 0 < ‖y‖)

def pullMarking : a.Marked y (τ.comap e.toMeasurableEquiv) (transported e u) :=
  ⟨g,ch,target.transported e (preserves e τ)⟩

include g ch target ht s in
theorem target_bound (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap τ u - Tube.firstGap ν p ≤ 3.357*‖y‖^2 - 1.148*a.transverse h l y := by
  rw [← first_gap e τ u]
  exact a.bound h s l y (a.pullMarking y e g ch target) ht size

variable (mean : SphericalMean p (q.res.lam 0)) (R : Resolvent q)
    (green : a.GreenInput h s l y (a.pullMarking y e g ch target) ht R)

include mean green in
theorem target_local (size : ‖y‖ ≤ 0.032845) :
    Tube.firstGap τ u - Tube.firstGap ν p ≤ -0.0648*‖y‖^2 := by
  rw [← first_gap e τ u]
  exact a.local_estimate h s l y (a.pullMarking y e g ch target) ht mean R green size

include mean green in
theorem target_full (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap τ u - Tube.firstGap ν p ≤ -0.04335*‖y‖^2 := by
  rw [← first_gap e τ u]
  exact a.full_estimate h s l y (a.pullMarking y e g ch target) ht mean R green size

#print axioms first_gap
#print axioms target_bound
#print axioms target_local
#print axioms target_full
end Quadratics.ChartData
end
end Bolza.Quasi.Surface
