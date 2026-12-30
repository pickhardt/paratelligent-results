import AlignedForms
import SurfaceOrientation

/-! All construction steps shared by the localization theorem,
the origin, and the global period input. -/
namespace Bolza.Geo.Separate
open PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000

variable {ρ : Point → ℝ} (s : Separate) (d : Density ρ) (k : BilinearLaws ρ s.hom)
    (t : Natural.Primitives s.hom s.paths) (ex : DeRhamExact s.hom)
    (u : Energy d) (v : MonicDisks ρ) (lift : v.Lifts) (H : SurfaceLaw)

include d in
theorem first :
    FirstRelations ρ (s.withPeriods t).laws.theory
      ((s.withPeriods t).pole (s.central k)) :=
  (s.withPeriods t).first (b := s.central k) (s.pairing k) d

include d in
theorem pull : DeRhamPullback ρ (s.withPeriods t).laws :=
  ((s.withPeriods t).normalized t).standard d

include ex u v lift H k in
theorem uniform : Uniformization ρ (s.withPeriods t).laws.hom :=
  H.integrable (s.first d k t) u ((s.central k).primitive d ex) (s.pull d t) lift

#print axioms first
#print axioms pull
#print axioms uniform
end
end Bolza.Geo.Separate
