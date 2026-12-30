import RSeamPolar

/-! The hyperbolic area measure on the centered patch of Euclidean radius
0.753 is the polar density pushed forward by the usual circle map. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000
open Real MeasureTheory ComplexTest Filter

def polarRectangle : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioc (0:ℝ) 0.753)).prod
    (volume.restrict (Set.Ioc (0:ℝ) (2*π)))

def polarArea : Measure (ℝ × ℝ) :=
  polarRectangle.withDensity (fun p => ENNReal.ofReal (volumeFactor p.1))

def hyperbolicPatch : Measure ℂ :=
  Measure.map (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) polarArea

end
end Klein.Stability.Tiles.Triangulation
