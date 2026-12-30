import GeoProperSubmersion
import GeoTransportProduct

/-! The geometric input for transport.

A product of the compact family over the disk is obtained by applying
the chart form of Ehresmann's theorem and triviality over a convex base.
That implication is supplied for the actual smooth surface family.
The cover record alone encodes only the topological facts used for
properness. It does not assert a smooth manifold structure.

Lean checks the conditions on the base, properness, surjectivity,
smoothness of the two equation maps, and surjectivity of their
differentials along both zero loci. The endpoint data then refer to
one product chart, with no marking chosen on intermediate fibers. -/
namespace Bolza.Geo
open PC PC.Parameters PC.MarkedCycles PeriodHodge MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

/-- The conclusion of the external geometric implication. -/
structure DiskProduct {T : Type} [TopologicalSpace T] (π : T → ParamDisk) where
  F : Type
  [fiberSpace : TopologicalSpace F]
  trivialize : T ≃ₜ (ParamDisk × F)
  over : ∀ q, (trivialize q).1 = π q

attribute [instance] DiskProduct.fiberSpace

/-- The last field is an application of the implicit function theorem
in the two charts, Ehresmann's theorem and bundle triviality over the disk.
It concerns this particular smooth realization of the family. -/
structure DiskFamily (a : Parameters) where
  T : Type
  [totalSpace : TopologicalSpace T]
  cover : a.Cover (fun z : ParamDisk => (z:ℂ)) T
  ehresmann : IsOpen ParamDisk → Convex ℝ ParamDisk →
    IsProperMap cover.π → Function.Surjective cover.π →
    (ContDiff ℂ ⊤ (equationMap a.poly) ∧
      ContDiff ℂ ⊤ (equationMap a.reciprocalFamily)) →
    (∀ z : ParamDisk, Submersive a.poly z ∧ Submersive a.reciprocalFamily z) →
    Nonempty (DiskProduct cover.π)

attribute [instance] DiskFamily.totalSpace

namespace DiskFamily
variable {a : Parameters} (d : DiskFamily a)

theorem has_product : Nonempty (DiskProduct d.cover.π) := by
  refine d.ehresmann Metric.isOpen_ball (convex_ball _ _) (disk_proper d.cover)
    d.cover.surjective a.smooth_charts ?_
  intro z
  apply a.submersive
  have hz := Metric.mem_ball.mp z.property
  rw [dist_zero_right] at hz
  exact hz.le

def product : DiskProduct d.cover.π := Classical.choice d.has_product

/-- The entire family of cycle coordinates is read using a single map
on loops in the model fiber. -/
def coordinates (read : (unitInterval → d.product.F) → Lattice)
    (u : unitInterval) (c : unitInterval → ℂ × ℂ) : Lattice :=
  read fun t => (d.product.trivialize (d.cover.affine (segment u,c t))).2

#print axioms has_product
end DiskFamily

variable {S X : Type}

/-- A geometric family with the usual homotopy and de Rham comparisons
for the chosen product. The reference end fixes the integral basis.
The other end uses the corresponding marking on cohomology. -/
structure Ehresmann (atlas : Atlas S X) (s : S) (a : Parameters) (r : Reference) where
  family : DiskFamily a
  read : (unitInterval → family.product.F) → Lattice
  free : ∀ H : unitInterval → unitInterval → family.product.F, Continuous (Function.uncurry H) →
    (∀ u, H u 1 = H u 0) → read (H 0) = read (H 1)
  start : ∀ c : Cycle, ∀ j : Fin 2,
    (∑ k : Fin 4, (family.coordinates read 0 (param c.x c.y) k : ℂ) * r.raw j k) =
      c.period j.val 0
  form : (ℂ → ℂ) → Ambient
  hodge : ∀ f, a.RegularForm f → form f ∈ (atlas.cohom (atlas.forget s)).hol
  integrate : ∀ f, a.RegularForm f → ∀ x y, RegularLoop (a.poly 1) x y →
    (∑ k : Fin 4, (family.coordinates read 1 (param x y) k : ℂ) *
      Change.complexify (atlas.mark s) (form f) k) =
      ∫ t in Ioc (0:ℝ) 1, deriv x t * f (x t) / y t

namespace Ehresmann
variable {atlas : Atlas S X} {s : S} {a : Parameters} {r : Reference}
    (d : Ehresmann atlas s a r)

def frame : ProductFrame a where
  T := d.family.T
  F := d.family.product.F
  cover := d.family.cover
  trivialize := d.family.product.trivialize
  over := d.family.product.over
  read := d.read
  free := d.free

def chart : ProductChart atlas s a r where
  frame := d.frame
  start := d.start
  form := d.form
  hodge := d.hodge
  integrate := d.integrate

include d in
theorem carries (e : atlas.reference = r.marking) :
    Fixed.Carries a (atlas.periods s) := d.chart.carries e

#print axioms chart
#print axioms carries
end Ehresmann
end
end Bolza.Geo
