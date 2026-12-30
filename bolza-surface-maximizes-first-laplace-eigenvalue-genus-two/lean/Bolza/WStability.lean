import WUniform
import WRealize

/-! # Quantitative comparison directly in the analytic model -/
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
    {σ : Measure X} {r : X → ℂ → X}

/-- The target is on the same marked surface, in the new charts. -/
structure Marked (y : Q) (σ : Measure X) (r : X → ℂ → X) where
  metric : ConformalChange (area ν) σ (a.model.eval y)
  coordinates : Change p r (a.model.eval y) metric.u
  calculus : Calculus σ r

/-- Length of the imaginary triple in the corrected complex orthonormal basis. -/
def transverse : ℝ := (ofCharts c h l a).visible (a.periods h l) y

theorem transverse_pair :
    (a.transverse h l y)^2 + (a.transverse h l (Complex.I • y))^2 = ‖y‖^2 :=
  (ofCharts c h l a).visible_pair c h (a.periods h l) y

variable [IsProbabilityMeasure σ] (d : a.Marked y σ r) (ht : 0 < ‖y‖) (size : ‖y‖ ≤ 0.04)

include d s ht size in
theorem bound :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ 3.357*‖y‖^2 - 1.148*a.transverse h l y :=
  (ofCharts c h l a).directional c h (a.periods h l) (a.analytic h l) s l y d.metric ht
    d.coordinates d.calculus size

include d s ht size in
theorem confinement (high : Tube.firstGap ν p ≤ Tube.firstGap σ r) :
    a.transverse h l y < 2.925*‖y‖^2 := by
  have g := a.bound h s l y d ht size
  linarith only [g,high,sq_pos_of_pos ht]

include d h s l ht size in
theorem large (big : 3.2*‖y‖^2 ≤ a.transverse h l y) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.3166*‖y‖^2 := by
  linarith only [a.bound h s l y d ht size,big]

include d h s l ht size in
theorem quarter_turn_drop {τ : Measure X} [IsProbabilityMeasure τ] {u : X → ℂ → X}
    (e : a.Marked (Complex.I • y) τ u) :
    min (Tube.firstGap σ r) (Tube.firstGap τ u) - Tube.firstGap ν p ≤ -0.677*‖y‖ := by
  have eq : ‖Complex.I • y‖ = ‖y‖ := by rw [norm_smul,Complex.norm_I,one_mul]
  have g := a.bound h s l y d ht size
  have j := a.bound h s l (Complex.I • y) e (by rwa [eq]) (by rwa [eq])
  rw [eq] at j
  have alt : 0.707*‖y‖ ≤ a.transverse h l y ∨
      0.707*‖y‖ ≤ a.transverse h l (Complex.I • y) := by
    by_contra! he
    have one := pow_le_pow_left₀ (show 0 ≤ a.transverse h l y from Real.sqrt_nonneg _) he.1.le 2
    have two := pow_le_pow_left₀
      (show 0 ≤ a.transverse h l (Complex.I • y) from Real.sqrt_nonneg _) he.2.le 2
    linarith only [one,two,a.transverse_pair h l y,sq_pos_of_pos ht]
  have norm := mul_le_mul_of_nonneg_right size ht.le
  rcases alt with b₁|b₂
  · linarith only [g,b₁,norm,ht,min_le_left (Tube.firstGap σ r) (Tube.firstGap τ u)]
  · linarith only [j,b₂,norm,ht,min_le_right (Tube.firstGap σ r) (Tube.firstGap τ u)]

#print axioms bound
#print axioms confinement
#print axioms large
#print axioms quarter_turn_drop
end Quadratics.ChartData
end
end Bolza.Quasi.Surface
