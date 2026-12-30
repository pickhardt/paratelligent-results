import FSMetric
import FRestricted
import MResults

/-! # Local loss for a single deformation
A trial at one point uses only the uniformizer and tangent charts there.
The parameter map and the outer annulus do not enter this statement. -/
namespace Klein.Hexagonal.Comparison
open Stability MetricComparison CellComparison KleinMap
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 56000
variable {E Y K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace Y] [MetricSpace K]
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner

theorem drop_of_upper {g v : ℝ} {a : Data E g} {h : E} (ht : 0 < ‖h‖)
    (hu : ‖h‖ ≤ 0.065) (d : Upper a h v) :
    loss ‖h‖ < g - v ∧ 0.0021*‖h‖ < g - v := by
  obtain ⟨c,u⟩ := d
  have hc := a.use.harmonic.continuous h
  have hs := small a h hu
  let metric := c.solver hc hs
  have ray : metric.Rayleigh a.use.seed.frame.tests v :=
    fun f t z p => u.trans (c.rayleigh hc hs f t z p)
  let frame := metric.frame hc hs a.use.base.marked.physical.model.surface.area
    (a.use.harmonic.mass a.use.disks.orthogonal h) ray
  let b : a.use.harmonic.Chart h v :=
    ⟨frame,a.use.seed.frame.vectors.green frame a.use.base.marked.physical.model.s
      (fun _ => Iff.rfl) rfl,rfl⟩
  have fall := b.deformation.fall ht hu
  exact ⟨fall,(linear_loss ht.le hu).trans_lt fall⟩

theorem local_drop {a : Data E (objective basepoint)} {p : Marking} {h : E}
    (ht : 0 < ‖h‖) {hu : ‖h‖ ≤ 0.065} (d : Stretch.Matched a h p hu) :
    loss ‖h‖ < first (Glued reference) - first (Glued p) ∧
    0.0021*‖h‖ < first (Glued reference) - first (Glued p) :=
  drop_of_upper ht hu (Stretch.matched_upper d)

#print axioms local_drop
end
end Klein.Hexagonal.Comparison
