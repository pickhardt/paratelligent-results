import NextApplied
import MomentSurface
import MomentDecision
import MomentBounds

/-! # Constructing the deformation input

Two tuples of functions, their covariance, the polynomial description
on one sector and the quantitative approximation estimates suffice.
All component bounds, pairings, moment identities and compression
parities are derived. -/
namespace Bolza.Crossing
open Quasi Quasi.Surface MeasureTheory Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
variable {B : Uniformized Geo.Quintic.base.moduli}

structure MomentData (q : OctagonCentral B) where
  raw : Raw (area B.ν)
  corrected : Raw (area B.ν)
  close : raw.Near corrected
  raw_law : letI := B.prob
            raw.Law q.toTriangle.toCentral.surface.orbit.mirrors
  corrected_law : letI := B.prob
                  corrected.Law q.toTriangle.toCentral.surface.orbit.mirrors
  base : letI := B.prob
         ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
           (raw.localAt (B.cover q.toTriangle.toCentral.surface.orbit.center (Triangle.cpx z))).Align
             (Moment.disk Cub.actual (Triangle.cpx z))

namespace MomentData
variable {q : OctagonCentral B} (d : MomentData q)

theorem bounds : d.raw.Bounds := by
  letI := B.prob
  let o := q.toTriangle.toCentral.surface
  let a := triangleAtlas B.ν o.res o.lengths o.orbit B.charts
  have base : Initial a d.raw := by
    filter_upwards [d.base] with z hz
    change (d.raw.localAt (o.orbit.mirrors.act (o.orbit.word 0)
      (B.cover o.orbit.center (Triangle.cpx z)))).Align _
    rw [o.local_value z]
    exact hz
  have e := Cert.allVerified
  rw [Bool.and_eq_true] at e
  exact all_bounds a d.raw o.reaches d.raw_law base e.1 Cub.actual.beltrami
    Cub.actual.norms.1.1 Cub.actual.norms.2.1.1 Cub.I1.2 Cub.I4.2

def seed := d.raw.seed d.corrected d.bounds d.close Cub.actual.norms.2.2.1

def companions : Geo.OtherFields q.toTriangle.toCentral := by
  letI := B.prob
  have e := Cert.allVerified
  rw [Bool.and_eq_true] at e
  have law := d.raw.laws d.corrected d.bounds d.close Cub.actual.norms.2.2.1
    d.raw_law d.corrected_law
  exact q.toTriangle.toCentral.surface.build B.centered q.toTriangle.toCentral.iso
    d.seed law d.base e.1 e.2

def samples : Deformation.Samples := Geo.withProjections q.toTriangle.toCentral d.companions

theorem realized : Geo.FromCentral B d.samples := ⟨q.toTriangle.toCentral,d.companions,rfl⟩

#print axioms bounds
#print axioms companions
#print axioms realized
end MomentData
end
end Bolza.Crossing
