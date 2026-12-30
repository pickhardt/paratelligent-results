import GeoReferenceRead
import GeoSymplectic

/-! The area of Bolza is 4π. The factor i/2 converts the wedge of
dz and its conjugate to Euclidean area. The reference periods use
the probability normalization and hence the factor i/(8π). -/
namespace Bolza.Geo
open PC PeriodHodge
open scoped ComplexConjugate
open Complex (I)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def factor : ℂ := I / (8 * Real.pi : ℂ)

theorem cross_bar (v w : Ambient) : cross (bar v) (bar w) = conj (cross v w) := by
  simp [bar,cross]

theorem scale_sq : Fixed.scale^2 = (normalization:ℂ) := by
  rw [Fixed.scale,← Complex.ofReal_pow,Real.sq_sqrt (by linarith only [size_lower] : 0 ≤ normalization)]

namespace Reference
variable (r : Reference)

structure Canonical : Prop where
  iso : ∀ i j, cross (r.raw i) (r.raw j) = 0
  gram : ∀ i j, factor * cross (r.raw i) (bar (r.raw j)) =
    if i = j then (normalization : ℂ) else 0

namespace Canonical
variable {r} (p : Canonical r)
include p

theorem pair (v w : Cohom) : omega v w = factor * cross (r.synthesis v) (r.synthesis w) := by
  have reverse (i j) : cross (bar (r.raw i)) (r.raw j) = -cross (r.raw j) (bar (r.raw i)) :=
    cross_skew _ _
  have g00 : factor * cross (r.raw 0) (bar (r.raw 0)) = Fixed.scale^2 := by
    rw [p.gram,if_pos rfl,scale_sq]
  have g01 : factor * cross (r.raw 0) (bar (r.raw 1)) = 0 := by
    rw [p.gram,if_neg (by decide)]
  have g10 : factor * cross (r.raw 1) (bar (r.raw 0)) = 0 := by
    rw [p.gram,if_neg (by decide)]
  have g11 : factor * cross (r.raw 1) (bar (r.raw 1)) = Fixed.scale^2 := by
    rw [p.gram,if_pos rfl,scale_sq]
  rw [r.synth,r.synth]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    cross_bar,p.iso,map_zero,reverse,mul_zero,add_zero,zero_add]
  change v.1 0*w.2 0 + v.1 1*w.2 1 - (w.1 0*v.2 0 + w.1 1*v.2 1) = _
  have nz := Fixed.scale_ne
  field_simp
  linear_combination (w.1 0*v.2 0-v.1 0*w.2 0)*g00 +
    (w.1 0*v.2 1-v.1 0*w.2 1)*g01 + (w.1 1*v.2 0-v.1 1*w.2 0)*g10 +
    (w.1 1*v.2 1-v.1 1*w.2 1)*g11

theorem pairing (u v : Ambient) :
    omega (r.marking u) (r.marking v) = factor * cross u v := by
  rw [p.pair,r.undo,r.undo]

omit p in
theorem conjugate (v : Ambient) : r.marking (bar v) = reflect (r.marking v) := by
  apply Fixed.bijective.1
  rw [r.compare,Fixed.real_periods,r.compare,eval_bar]
  rfl

#print axioms pairing
end Canonical
end Reference
end
end Bolza.Geo
