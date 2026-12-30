import GLocal
import GGeometry
import GWeakSobolev
import WTargets

/-! # Quantitative comparison for a harmonic chart change

The change between two hyperbolic atlases is given directly, along
with smoothness of the conformal factor. The marked correction, weak
resolvent, and all four normalized residuals are constructed here.
The center and target need not have the same underlying point set.
-/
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
    {v : X → ℝ} (ch : Change p (transported e u) (a.model.eval y) v)
    (target : Calculus τ u)
    (laws : HyperbolicLaws c (area ν) (τ.comap e.toMeasurableEquiv) (transported e u))
    (reg : C2 p v) (mean : SphericalMean p (q.res.lam 0))
    (sob : Green.SobolevEstimate (area ν) p)
    (ht : 0 < ‖y‖)

include h l in
theorem point_lt (size : ‖y‖ ≤ 0.04) (x : X) : ‖a.model.eval y x‖ < 1 := by
  have small : ‖a.model.eval y x‖ ≤ 0.535*‖y‖ :=
    (ofCharts c h l a).eval_cap c h (a.periods h l) (a.analytic h l) y x
  linarith only [size,small]

def corrected (size : ‖y‖ ≤ 0.04) :
    a.Marked y (τ.comap e.toMeasurableEquiv) (transported e u) :=
  a.pullMarking y e (laws.correction (a.model.analytic y) (a.point_lt h l y size) reg ch
    (q.res.calculus.intrinsic _ reg).1) ch target

include h s l ch target laws reg mean sob ht in
theorem marked_local (size : ‖y‖ ≤ 0.032845) :
    Tube.firstGap τ u - Tube.firstGap ν p ≤ -0.0648*‖y‖^2 := by
  rw [← first_gap e τ u]
  exact a.local_drop h s l y (a.corrected h l y e ch target laws reg (size.trans (by norm_num)))
    ht (Green.elliptic_of_sobolev q.res.calculus sob) reg (fun _ => rfl) mean size

include h s l ch target laws reg mean sob ht in
theorem marked_full (size : ‖y‖ ≤ 0.04) :
    Tube.firstGap τ u - Tube.firstGap ν p ≤ -0.04335*‖y‖^2 := by
  rw [← first_gap e τ u]
  exact a.full_drop h s l y (a.corrected h l y e ch target laws reg size)
    ht (Green.elliptic_of_sobolev q.res.calculus sob) reg (fun _ => rfl) mean size

include h s l ch target laws reg mean sob ht in
theorem marked_strict (size : ‖y‖ ≤ 0.04) : Tube.firstGap τ u < Tube.firstGap ν p := by
  have drop := a.marked_full h s l y e ch target laws reg mean sob ht size
  linarith only [drop,sq_pos_of_pos ht]

#print axioms corrected
#print axioms marked_local
#print axioms marked_full
#print axioms marked_strict
end Quadratics.ChartData
end
end Bolza.Quasi.Surface
