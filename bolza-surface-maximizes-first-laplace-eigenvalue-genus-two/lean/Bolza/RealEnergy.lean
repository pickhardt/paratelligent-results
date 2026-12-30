import RealMonicHarmonic
import RealPeriods
import RealDerivative
import RealHodge
import RealQuadraticDisk
import RealFields

/-! The operator model for the actual central fiber. The underlying
spaces are smooth functions on the two charts, L² in a measurable unit
coframe, and the span in L² of three products. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PeriodHodge
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

structure Energy {ρ : Point → ℝ} (d : Density ρ) : Prop where
  finite : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ)
  hodge : SmoothHodge d (del ρ finite)

namespace Energy
variable {ρ : Point → ℝ} {d : Density ρ}
    (u : Energy d) {r : Reference} (p : r.Canonical) (v : MonicDisks ρ)

def data : HarmonicData (SheetArea.measure ρ) :=
  d.harmonic p (del ρ u.finite) u.hodge.stokes u.hodge.orthogonal u.hodge.dense

def smooth : Smooth r (Forms ρ) ↥functions :=
  d.smooth p (del ρ u.finite) u.hodge.stokes u.hodge.orthogonal u.hodge.dense

def bundle := d.product.quadratic.metric (v.model d.product) d.invariance
  (u.smooth p).eta (d.monic p (del ρ u.finite) u.hodge.stokes u.hodge.orthogonal u.hodge.dense)

theorem smooth_bel (h : d.product.Q) :
    (u.bundle p v).bel h ∈ (Probe.canonical ρ).tensor :=
  d.product.quadratic.smooth_bel h

theorem components (w : functions) (x y : d.space) :
    (u.smooth p).closed (del ρ u.finite w + x.val,
      del ρ u.finite (functions.conjugation w) + y.val) ∧
    (u.smooth p).periods (del ρ u.finite w + x.val,
      del ρ u.finite (functions.conjugation w) + y.val) = d.period r x + bar (d.period r y) :=
  ⟨⟨w,x,y,rfl,rfl⟩,(u.data p).periods_decomposition _ w x y rfl rfl⟩

#print axioms smooth
#print axioms bundle
#print axioms smooth_bel
#print axioms components
end Energy
end
end Bolza.Geo
