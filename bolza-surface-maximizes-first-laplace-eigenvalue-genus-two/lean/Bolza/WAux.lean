import WAuxGram

/-! # Correction modes of the normalized odd deformation

The two pairs are evaluated at the same three coordinates. Their rows
therefore represent the correction and its gradient in the same frames.
The energy scale is determined by the coefficient A. -/
namespace Bolza.Quasi.Surface.Quadratics
open MeasureTheory Metric Filter Topology Moment Deformation
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors} (m : Quadratics q b)
    (c : Tube.Centered p) (h : Patches q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam) (w : First.V) (t : ℝ)

theorem auxEnergy : ‖h.gluedE 0‖^2 = lam + 3*((m.samples c h s l).coeff hl).A := by
  have a := (auxAction b c h l).scalar 1 1
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at a
  change _ = lam + 3 * (((‖h.gluedE 0‖^2 + ‖h.gluedE 1‖^2) / 2 - lam) / 3)
  rw [a]
  ring

def auxB := (auxValues c l).average (w 0 / t) (w 1 / t) (w 2 / t)

def auxCost :=
  (auxGradients b c h l (m.auxEnergy c h s l hl)).average (w 0 / t) (w 1 / t) (w 2 / t)

def auxModes : Correct.Modes (area ν) (Real.sqrt (First.sq w) / t)
    (auxB c l w t) (m.auxCost c h s l hl w t) lam ((m.samples c h s l).coeff hl).A where
  values := auxValues c l
  gradients := auxGradients b c h l (m.auxEnergy c h s l hl)
  i := w 0 / t
  j := w 1 / t
  k := w 2 / t
  coordinates := by
    rw [div_pow,Real.sq_sqrt (by unfold First.sq; positivity)]
    simp only [div_pow,First.sq,add_div]
  mass := rfl
  dirichlet := rfl

#print axioms auxEnergy
#print axioms auxModes
end
end Bolza.Quasi.Surface.Quadratics
