import RealHomology
import RealSign
import RealIndependence

/-! The target and its marking are computed from a single geometric
family. Only general homology, Hodge and fibration laws are used. -/
namespace Bolza.Geo.HodgeTheory
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable (h : HodgeTheory) (r : Meromorphic h.hom)
    (p : r.data.reference.Canonical) (eh : ClassicalEhresmann) (a : Parameters)

def atlas : Atlas (Marked Moduli) Moduli where
  forget := Marked.point
  cohom x := (h.fiber x).polarized
  mark s := s.change
  reference := r.data.reference.marking
  polarized s := s.symp

def product : DiskProduct (actual a).cover.π := Classical.choice (actual_product a eh)

def transported := motion (product eh a) h.hom.cycles

def curve : Marked Moduli where
  point := (Quintic.target a).moduli
  change := (h.transported eh a).e
  symp := (h.transported eh a).oriented r.data.reference (fun _ => rfl)
    (h.deRham (Quintic.target a)) p (h.positive _)

theorem point : (h.curve r p eh a).point = (Quintic.target a).moduli := rfl

def comparison : FiberComparison (h.atlas r) (h.curve r p eh a) a r.data.reference
    (actual a) (product eh a) where
  read := reading (product eh a) h.hom.cycles
  free := read_free _ _
  start v j := by
    rw [read_start]
    have e := r.data.deRham (Bilinear.monic j.val)
      (Bilinear.monic_regular j.val (finite_regular j.val))
      ⟨Bilinear.expand (Laurent.expansion j.val)⟩ v
    refine e.trans ?_
    simp [Bilinear.monic,Cycle.period,Cycle.form,PC.alpha,div_eq_mul_inv]
  form := (h.deRham (Quintic.target a)).period
  hodge f hf := (h.deRham _).hol f (Quintic.first hf)
  integrate f hf x y l := (h.transported eh a).integrate (h.deRham _) f hf x y l

def fibration : Fibration (h.atlas r) (h.curve r p eh a) a r.data.reference :=
  (h.comparison r p eh a).fibration

theorem plane :
    Fixed.movingPlane a = (h.atlas r).periods (h.curve r p eh a) :=
  ((h.fibration r p eh a).carries eh rfl).plane ((h.atlas r).rank _)

#print axioms curve
#print axioms fibration
#print axioms plane
end
end Bolza.Geo.HodgeTheory
