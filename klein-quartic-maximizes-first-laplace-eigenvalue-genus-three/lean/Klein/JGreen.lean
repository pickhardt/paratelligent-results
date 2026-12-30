import HTorus

/-! # Green's formula for pushed cylinder profiles

Use distance r from the geodesic and arclength along it. The Fermi
area density is cosh r. For an arclength-invariant function the
outward flux is cosh r times its derivative. The field defining the
weak Laplacian has density equal to the derivative of that flux.
The input Green identity uses only these first-order geometric laws. -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 23000
variable {X : Type} {lam : ℝ} {W : Primitive.Weak lam X}

namespace Cylinder

def arg (i : ℕ) (r : ℝ) := 6*sinh r - i

/-- Flux continuity at interior panel boundaries and zero flux at each
end ensure that the weak Laplacian has no singular part. -/
structure Divergence (f j b : Field) : Prop where
  jet : ∀ i ∈ range 15, ∀ r,
    HasDerivAt (f i ∘ arg i) (j i (arg i r)/cosh r) r ∧
    HasDerivAt (j i ∘ arg i) (cosh r * b i (arg i r)) r
  continuous : regular b
  join : ∀ i ∈ range 14, f i 1 = f (i+1) 0 ∧ j i 1 = j (i+1) 0
  ends : j 0 0 = 0 ∧ f 14 1 = 0 ∧ j 14 1 = 0

def flux (d : Field) : Field := fun i t => (36+((i:ℝ)+t)^2)*d i t/6
def laplace (d u : Field) : Field := fun i t => (36+((i:ℝ)+t)^2)*u i t + 2*(i+t)*d i t

theorem coordinates {f d u : Field} (v : Smooth f d u) : Divergence f (flux d) (laplace d u) := by
  constructor
  · intro i hi r
    have a : HasDerivAt (arg i) (6*cosh r) r :=
      ((hasDerivAt_sinh r).const_mul 6).sub_const (i:ℝ)
    obtain ⟨p,q⟩ := v.jet i hi (arg i r)
    constructor
    · convert p.comp r a using 1
      rw [div_eq_iff (cosh_pos _).ne']
      unfold flux arg
      linear_combination -6*d i (6*sinh r-i) * cosh_sq r
    · have m := (((((hasDerivAt_id' (arg i r)).const_add (i:ℝ)).pow 2).const_add 36).mul q).div_const 6
      convert m.comp r a using 1
      unfold laplace
      ring
  · intro i hi
    have h : Continuous (d i) := continuous_iff_continuousAt.mpr
      fun x => (v.jet i hi x).2.continuousAt
    have t := v.second i hi
    unfold laplace
    fun_prop
  · intro i hi
    obtain ⟨p,q⟩ := v.join i hi
    refine ⟨p,?_⟩
    simp [flux,q]
  · simp [flux,v.ends.1,v.ends.2.1,v.ends.2.2]

end Cylinder

/-- Weak Green identity for an even finite sum of cylinder fields.
The negative divergence convention makes the energy nonnegative. -/
structure Dirichlet (A : Area W) (s : Sheets X) : Prop where
  weak : ∀ f j b, Cylinder.Divergence f j b →
    W.domain (s.push f) ∧ Integrable (fun x => (s.push f x)^2) A.μ ∧
    Integrable (fun x => s.push f x*s.push b x) A.μ ∧
    (∫ x, s.push f x*s.push b x ∂A.μ) = - W.energy (s.push f)

namespace Dirichlet
variable {A : Area W} {s : Sheets X} (h : Dirichlet A s)
open Cylinder

theorem push (s : Sheets X) (f d u : Field) (x : X) :
    s.push (radial f d u) x = s.push f x + s.push (laplace d u) x/G := by
  unfold Sheets.push
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  rfl

include h in
theorem green : ∀ f d u, Smooth f d u →
    W.domain (s.push f) ∧ Integrable (fun x => (s.push f x)^2) A.μ ∧
    Integrable (fun x => s.push f x*s.push (radial f d u) x) A.μ ∧
    (∫ x, s.push f x*s.push (radial f d u) x ∂A.μ) =
      (∫ x, (s.push f x)^2 ∂A.μ) - W.energy (s.push f)/G := by
  intro f d u v
  letI := A.measurable
  obtain ⟨dom,sq,mul,green⟩ := h.weak _ _ _ (coordinates v)
  refine ⟨dom,sq,?_⟩
  have e (x : X) : s.push f x*s.push (radial f d u) x =
      (s.push f x)^2 + (s.push f x*s.push (laplace d u) x)/G := by
    rw [push]
    ring
  simp_rw [e]
  refine ⟨sq.add (mul.div_const G),?_⟩
  rw [integral_add sq (mul.div_const G),integral_div,green,neg_div,sub_eq_add_neg]
#print axioms green
end Dirichlet
end
end Klein.Spline
