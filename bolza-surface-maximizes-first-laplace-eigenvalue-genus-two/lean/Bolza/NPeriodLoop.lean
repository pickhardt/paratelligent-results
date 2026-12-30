import KMobiusLift
import IPeriodPair
import RealCycles

/-! # Lifting regular period cycles through a branch equivalence

A branch equivalence can move infinity. Since infinity is a branch
point, the denominator of the new affine coordinate never vanishes
on a regular loop. Thus a single affine formula computes each integral.
-/
namespace Bolza.Geo.Mobius
open PC.MarkedCycles MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {m : Mobius} {P Q : Quintic} {s : ℂ}
    {x y : ℝ → ℂ} (h : m.Pulls P Q s) (ns : s ≠ 0) (r : RegularLoop P.f x y)

def dx (m : Mobius) (x : ℝ → ℂ) (t : ℝ) := m.c * x t + m.d

def newX (m : Mobius) (x : ℝ → ℂ) (t : ℝ) := (m.a * x t + m.b) / m.dx x t

def newY (m : Mobius) (s : ℂ) (x y : ℝ → ℂ) (t : ℝ) := s * y t / (m.dx x t)^3

include h ns r

theorem Pulls.denom {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : m.dx x t ≠ 0 := by
  have e : y t ^ 2 = form P (x t) 1 := by rw [form_front,r.onCurve t ht]
  have eq := h.equation (Or.inr one_ne_zero) e
  intro bad
  have z : m.denominator (x t) 1 = 0 := by simpa [denominator,dx] using bad
  rw [z] at eq
  exact pow_ne_zero 2 (mul_ne_zero ns (r.nonzero t ht)) (by simpa [form] using eq)

theorem Pulls.newX_deriv {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (m.newX x) ((m.a*m.d-m.b*m.c) * deriv x t / (m.dx x t)^2) t := by
  have d := (r.diff t ht).hasDerivAt
  have a := ((d.const_mul m.a).add_const m.b).div
    ((d.const_mul m.c).add_const m.d) (h.denom ns r ht)
  convert a using 1
  unfold dx
  ring

theorem Pulls.regular_loop : RegularLoop Q.f (m.newX x) (m.newY s x y) := by
  have cx : ContinuousOn x (Icc (0:ℝ) 1) :=
    fun t ht => (r.diff t ht).continuousAt.continuousWithinAt
  have cd : ContinuousOn (m.dx x) (Icc (0:ℝ) 1) :=
    (continuousOn_const.mul cx).add continuousOn_const
  have nz : ∀ t ∈ Icc (0:ℝ) 1, m.dx x t ≠ 0 := fun _ ht => h.denom ns r ht
  refine ⟨fun _ ht => (h.newX_deriv ns r ht).differentiableAt,?_,?_,?_,?_,?_,?_⟩
  · exact ((continuousOn_const.mul r.smooth).div (cd.pow 2)
      (fun t ht => pow_ne_zero _ (nz t ht))).congr
        (fun t ht => (h.newX_deriv ns r ht).deriv)
  · exact (continuousOn_const.mul r.lift).div (cd.pow 3)
      (fun t ht => pow_ne_zero _ (nz t ht))
  · simp only [newX,dx,r.closedX]
  · simp only [newY,dx,r.closedX,r.closedY]
  · intro t ht
    have eq : y t ^ 2 = form P (x t) 1 := by rw [form_front,r.onCurve t ht]
    have p := h.equation (Or.inr one_ne_zero) eq
    simp only [numerator,denominator,mul_one] at p
    rw [newY,div_pow,← pow_mul,p]
    exact (normalize_front Q _ _ (s*y t) (nz t ht)).2
  · intro t ht
    exact div_ne_zero (mul_ne_zero ns (r.nonzero t ht)) (pow_ne_zero _ (nz t ht))

theorem Pulls.map_loop :
    m.liftMap P Q s ∘ P.loop x y = Q.loop (m.newX x) (m.newY s x y) := by
  funext t
  have eq : y t ^ 2 = form P (x t) 1 := by rw [form_front,r.onCurve t t.property]
  change m.liftMap P Q s (P.aff (x t,y t)) = _
  rw [← out_front,lift_out _ _ _ _ _ _ _ (Or.inr one_ne_zero) eq]
  simp only [send,numerator,denominator,mul_one]
  exact (normalize_front Q _ _ _ (h.denom ns r t.property)).1

theorem Pulls.integrand (u v : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    deriv (m.newX x) t * (u + v * m.newX x t) / m.newY s x y t =
    deriv x t * ((m.a*m.d-m.b*m.c)/s * (u*m.d+v*m.b) +
      (m.a*m.d-m.b*m.c)/s * (u*m.c+v*m.a) * x t) / y t := by
  rw [(h.newX_deriv ns r ht).deriv,newX,newY]
  have nd := h.denom ns r ht
  have ny := r.nonzero t ht
  field_simp
  unfold dx
  ring

#print axioms Pulls.regular_loop
#print axioms Pulls.map_loop
#print axioms Pulls.integrand
end
end Bolza.Geo.Mobius
