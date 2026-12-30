import PeriodHodgeBasis
import PeriodGraphFrame

/-! The Hodge construction and the transported target use the same pair
of orthonormal bases. -/
namespace Bolza.PeriodHodge.Surface
noncomputable section
set_option maxHeartbeats 2000000
variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (d : Surface H U V W)

def model : PeriodHodge H U V Symmetric W where
  M := d.M
  eta := d.eta
  unit := d.unit
  del := d.del
  bar := d.bar
  K := LinearMap.range d.embed
  split := by
    intro v
    obtain ⟨w,z,h⟩ := d.split v
    exact ⟨w,z,by rw [h,add_sub_cancel_left]⟩
  orth := by
    rintro w _ ⟨z,rfl⟩
    exact d.orth w z
  equal := d.equal
  cup := d.cup
  hol := d.hol
  anti := by
    rintro w _ ⟨z,rfl⟩
    exact d.closed w z
  stokes := d.stokes
  commute := d.commute
  col := d.col
  frob := d.frob
  pack := d.pack
  coords := d.coords

def frame : PC.Frame d.model where
  embed := d.embed
  harmonic z := ⟨z,rfl⟩
  unitary := d.unitary
  dual := d.dual

theorem parseval (v : V) (hv : v ∈ d.model.K) :
    ‖v‖^2 = ‖d.model.cup (d.model.eta 0) v‖^2 + ‖d.model.cup (d.model.eta 1) v‖^2 := by
  obtain ⟨z,rfl⟩ := hv
  change ‖d.embed z‖^2 = ‖d.cup (d.eta 0) (d.embed z)‖^2 + ‖d.cup (d.eta 1) (d.embed z)‖^2
  rw [d.dual,d.dual,d.unitary]

#print axioms model
#print axioms frame
#print axioms parseval
end
end Bolza.PeriodHodge.Surface
