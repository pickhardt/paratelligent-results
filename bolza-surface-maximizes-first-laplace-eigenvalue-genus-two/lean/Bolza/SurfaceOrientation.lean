import RealPrimitive
import RealAntiderivative
import FrameSurface
import PositiveMap

/-! The input theorem on surfaces is a statement in ordinary charts.
Its hypotheses and conclusion are independent of period coordinates
and of the auxiliary hyperbolic metric. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve PC PeriodHodge
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 3400000
set_option maxRecDepth 10000

variable {ρ : Point → ℝ} {s : PeriodLaws} {b : SinglePole s.hom} {d : Density ρ}

theorem SurfaceLaw.oriented (H : SurfaceLaw)
    (k : FirstRelations ρ s.theory b) (u : Energy d)
    (split : HodgeSplitting ρ) (pull : DeRhamPullback ρ s) :
    FrameUniformization ρ s.hom := by
  intro a ha c hc sq pos
  obtain ⟨q,f,sm,cf⟩ := H.realize d a ha c hc sq pos
  exact ⟨q,f,cf.positive k u split pull sm pos,sm,cf⟩

theorem SurfaceLaw.integrable (H : SurfaceLaw)
    (k : FirstRelations ρ s.theory b) (u : Energy d)
    (pr : PrimitiveLaw ρ b.basis) (pull : DeRhamPullback ρ s)
    {v : MonicDisks ρ} (l : v.Lifts) : Uniformization ρ s.hom :=
  (H.oriented k u (b.splitting d localAntiderivative pr) pull).toUniformization (l.metric d) d

#print axioms SurfaceLaw.oriented
#print axioms SurfaceLaw.integrable
end
end Bolza.Geo
