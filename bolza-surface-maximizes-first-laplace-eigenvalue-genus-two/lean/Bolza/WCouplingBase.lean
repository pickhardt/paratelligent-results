import WCouplingInt
import WCouplingPoint
import WCompression

/-! # Reading the mixed matrix from the actual corrected fields -/
namespace Bolza.Quasi.Surface
open MeasureTheory Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 21000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam)

def mixed := Cross.state (h.firstT c b.iso) h.gluedE m.corrected

include l in
theorem mixed_covariant : Covariant q.orbit.mirrors (m.mixed c h) := by
  intro i
  filter_upwards [h.true_covariance b c l.laws m.corrected (m.corrected_law c h) i] with x hx
  exact hx.act true

theorem beta_trace :
    ((m.samples c h s l).coeff hl).β = Cross.M (area ν) (m.mixed c h) 0 0 +
      Cross.M (area ν) (m.mixed c h) 1 1 + Cross.M (area ν) (m.mixed c h) 2 2 := by
  have d (i : Fin 3) := (Cross.entry (h.firstT c b.iso) h.gluedE m.corrected i i).2
  unfold mixed
  rw [← d 0,← d 1,← d 2]
  rfl

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure ν] in
theorem mixed_row {D : ℝ} (g : Correct.Ortho (area ν) D)
    (w : First.V) (t₀ : ℝ) (x : X) (u : State)
    (a : g.u x = star (u.h 0)) (d : g.v x = star (u.h 1)) (j : Fin 3) :
    g.row (w 0/t₀) (w 1/t₀) (w 2/t₀) j x =
      (-gamma*(w j/t₀)) • star (Cross.aux u j) := by
  have z : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases z with rfl|rfl|rfl <;>
    norm_num [Correct.Ortho.row,Correct.Ortho.mode,Cross.aux,State.left,State.right,
      show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,a,d,Complex.real_smul,
      Complex.star_def] <;> ring

#print axioms beta_trace
#print axioms mixed_row
end Quadratics
end
end Bolza.Quasi.Surface
