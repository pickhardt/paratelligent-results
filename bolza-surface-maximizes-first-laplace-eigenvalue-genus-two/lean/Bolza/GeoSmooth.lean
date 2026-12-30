import GeoWedge
import GeoHilbertWeak

/-! Smooth de Rham data on the central fiber. The bilinear formula against
exact forms gives the test identity. Against the two normalized forms it
identifies the coordinates used by the Hilbert space construction. -/
namespace Bolza.Geo
open PC PeriodHodge
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

structure Smooth (r : Reference) (U A : Type)
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] extends ClosedForms r U where
  del : A →ₗ[ℂ] U
  j : A →ₗ[ℝ] A
  involution : Function.Involutive j
  exactForm : ∀ w, closed (del w,del (j w)) ∧ periods (del w,del (j w)) = 0
  hol : Submodule ℂ U
  hol_closed : ∀ y ∈ hol, closed (y,0)
  riemannRoch : Module.finrank ℂ hol = 2
  eta_mem : ∀ i, eta i ∈ hol
  forms : Set U
  dense_forms : Dense forms
  hodge : ∀ x ∈ forms, ∃ w : A, ∃ y ∈ hol, x = del w + y

namespace Smooth
variable {r : Reference} {U A : Type}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] (s : Smooth r U A)

theorem test {a : U × U} (ha : s.closed a) (w : A) :
    ⟪s.del (s.j w),a.1⟫_ℂ = ⟪a.2,s.del w⟫_ℂ := by
  have e := s.riemann _ _ ha (s.exactForm w).1
  rw [(s.exactForm w).2,map_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
    (mul_ne_zero (by norm_num) Complex.I_ne_zero))

def raw (p : r.Canonical) : GeoHilbert.Raw U A where
  eta := s.eta
  orthonormal := s.toClosedForms.orthonormal p
  del := s.del
  j := s.j
  involution := s.involution
  stokes w z := s.test (s.exactForm w).1 z
  hol := s.hol
  riemannRoch := s.riemannRoch
  eta_mem := s.eta_mem
  closed y hy w := by
    have e := s.test (s.conjugate _ (s.hol_closed _ hy)).1 w
    exact e.symm.trans (inner_zero_right _)
  forms := s.forms
  dense_forms := s.dense_forms
  hodge := s.hodge

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace U]
    (p : r.Canonical) (M : H →ₗ[ℝ] U →ₗ[ℝ] U)
    (commute : ∀ h x y, ⟪M h y,x⟫_ℂ = ⟪M h x,y⟫_ℂ)

theorem weak {a : U × U} (ha : s.closed a) :
    ((s.raw p).smooth.data.surface M commute).WeakClosed a :=
  ((s.raw p).weakClosed_iff M commute a).mpr (s.test ha)

theorem coordinates {a : U × U} (ha : s.closed a) :
    ((s.raw p).smooth.data.surface M commute).cohom a = κ • r.marking (s.periods a) := by
  let d := (s.raw p).smooth.data.surface M commute
  apply Prod.ext
  · funext i
    change d.cup a.1 (d.embed (Pi.single i 1)) = _
    rw [← d.basis]
    exact s.toClosedForms.first p ha i
  · funext i
    exact s.toClosedForms.second p ha i

#print axioms raw
#print axioms weak
#print axioms coordinates
end Smooth
end
end Bolza.Geo
