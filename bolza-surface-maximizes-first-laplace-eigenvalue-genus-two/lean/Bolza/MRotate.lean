import MSpectral
import JClassical
import HScalarFrame
import ProjTurnGap

/-! # Reorienting a basis and retaining one marked chart

An angle is constant on each individual parameter disk. Thus there
is no base-point derivative of the angle in the eigenfunction equation.
The marked angle is fixed separately, after selecting a Borel frame.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}

/-- The change of angles preserves the very same eigenbasis and representatives. -/
def DiskBasis.orient (d : DiskBasis μ p) {a : X → ℂ} (ha : ∀ x, ‖a x‖ = 1) :
    DiskBasis μ (turnCharts p a) where
  basis := d.basis
  constant := d.constant
  lam := d.lam
  ordered := d.ordered
  φ := d.φ
  version := d.version
  smooth i := GreenDisk.disk_two ((d.spectralData.smooth i).turned a)
  equation i x := by
    have h := (d.spectralData.smooth i).turned a
    have e := congrFun (unturn_c2 ha h).2 x
    rw [lap_disk (GreenDisk.disk_two h),d.spectralData.eigen] at e
    change d.lam i * d.φ i x = -GreenDisk.trace (d.φ i ∘ turnCharts p a x) / 4 at e
    linarith only [e]

variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [BorelSpace X]
    {ν : Measure X}

/-- The reoriented maps are measurable at every parameter in the unit disk. -/
theorem orient_at (c : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x)) (o : X) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧ turnCharts p a o = p o ∧
      ∀ z ∈ Tube.unitDisk, Measurable fun x => turnCharts p a x z := by
  classical
  obtain ⟨b,hb,m⟩ := c.borel_rotation (fun x => (charts x).meas)
  let a (x : X) := if x = o then (1 : ℂ) else b x
  refine ⟨a,fun x => ?_,?_,?_⟩
  · by_cases h : x = o <;> simp [a,h,hb]
  · funext z
    simp [turnCharts,a]
  · intro z hz
    have e : (fun x => turnCharts p a x z) =
        ({o} : Set X).piecewise (fun _ => p o z) (fun x => p x (b x * z)) := by
      funext x
      by_cases h : x = o <;> simp [turnCharts,a,h]
    rw [e]
    exact measurable_const.piecewise (measurableSet_singleton o) (m z hz)

#print axioms DiskBasis.orient
#print axioms orient_at
end
end Bolza.Quasi.Surface
