import NineteenMultiplicity
import EighteenEnclosure

/-! # The normalized chart measure and the area used by the trial program -/
namespace Bolza.Quasi.Surface
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000
variable {X : Type} [MeasurableSpace X] (ν : Measure X)
def area : Measure X := ENNReal.ofReal (4*Real.pi) • ν
variable [IsProbabilityMeasure ν]

instance area_finite : IsFiniteMeasure (area ν) := by
  constructor
  simp [area]

theorem area_volume : (area ν).real Set.univ = 4 * Real.pi := by
  simp [area,Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ 4*Real.pi)]

variable [TopologicalSpace X] [BorelSpace X] [T2Space X]
   {p : X → ℂ → X} (s : Resolution (area ν) p) (lengths : PeriodDisk.BolzaSystole p)
    (o : Mirrors.SectorOrbit (area ν) p) (charts : ∀ x, Disk.Chart ν (p x))

def triangleAtlas : Lens.TriangleCover (s.model (area_volume ν)) Triangle.P Triangle.Q := by
  letI : TopologicalSpace (s.model (area_volume ν)).X := inferInstanceAs (TopologicalSpace X)
  letI : T2Space (s.model (area_volume ν)).X := inferInstanceAs (T2Space X)
  letI : @BorelSpace (s.model (area_volume ν)).X _ (s.model (area_volume ν)).meas :=
    inferInstanceAs (BorelSpace X)
  exact Mirrors.SectorOrbit.atlas (m:=s.model (area_volume ν)) (p:=p) o (ν:=ν) rfl lengths charts

theorem atlasWords :
    Mirrors.Words (triangleAtlas ν s lengths o charts).tiles o.mirrors := by
  letI : TopologicalSpace (s.model (area_volume ν)).X := inferInstanceAs (TopologicalSpace X)
  letI : T2Space (s.model (area_volume ν)).X := inferInstanceAs (T2Space X)
  letI : @BorelSpace (s.model (area_volume ν)).X _ (s.model (area_volume ν)).meas :=
    inferInstanceAs (BorelSpace X)
  exact Mirrors.SectorOrbit.words (m:=s.model (area_volume ν)) (p:=p) o (ν:=ν) rfl lengths charts

#print axioms triangleAtlas
#print axioms atlasWords
end
end Bolza.Quasi.Surface
