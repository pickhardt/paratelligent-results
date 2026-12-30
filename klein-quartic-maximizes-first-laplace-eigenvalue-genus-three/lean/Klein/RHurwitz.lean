import RIntegral

/-! Coordinates on the order in the basis 1, g₂, g₃, g₂g₃ of Katz,
Schaps and Vishne, Theorem 4.2. The trace of g₂g₃ is minus t.
All polynomial identities hold at all three embeddings. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

structure Hurwitz where
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  d : ℝ → ℝ
  ia : IntegralCubic a
  ib : IntegralCubic b
  ic : IntegralCubic c
  id : IntegralCubic d

namespace Hurwitz
variable (q : Hurwitz)

def t (x : ℝ) := x^2+x-1

theorem integral_t : IntegralCubic t :=
  (IntegralCubic.X.sq.add IntegralCubic.X).sub IntegralCubic.one

def trace (x : ℝ) := 2*q.a x + q.c x - t x * q.d x
def nrd (x : ℝ) := (q.a x)^2 + (q.b x)^2 + (q.c x)^2 + (q.d x)^2 +
  q.a x*q.c x - t x*q.a x*q.d x + t x*q.b x*q.c x + q.b x*q.d x

theorem integral_norm : IntegralCubic q.nrd :=
  ((((((q.ia.sq.add q.ib.sq).add q.ic.sq).add q.id.sq).add
    (q.ia.mul q.ic)).sub ((integral_t.mul q.ia).mul q.id)).add
      ((integral_t.mul q.ib).mul q.ic)).add (q.ib.mul q.id)

def principal : Hurwitz where
  a x := 1 + (x-2)*q.a x
  b x := (x-2)*q.b x
  c x := (x-2)*q.c x
  d x := (x-2)*q.d x
  ia := IntegralCubic.one.add ((IntegralCubic.X.sub IntegralCubic.two).mul q.ia)
  ib := (IntegralCubic.X.sub IntegralCubic.two).mul q.ib
  ic := (IntegralCubic.X.sub IntegralCubic.two).mul q.ic
  id := (IntegralCubic.X.sub IntegralCubic.two).mul q.id

theorem trace_congruent (x : ℝ) (h : q.principal.nrd x = 1) :
    q.principal.trace x = 2 + (x-2)^2 * (-q.nrd x) := by
  simp only [nrd,principal,trace] at *
  linear_combination h

def axis (x : ℝ) := 2*q.b x + t x*q.c x + q.d x

theorem split (x : ℝ) :
    4*q.nrd x = q.trace x^2 + q.axis x^2 + (3-t x^2)*(q.c x^2 + q.d x^2) := by
  unfold nrd trace axis
  ring

def alpha (x : ℝ) : ℂ := ⟨q.trace x/2,q.axis x/2⟩
def beta (x : ℝ) : ℂ := (Real.sqrt (t x^2-3) / 2 : ℝ) * (⟨q.c x,q.d x⟩ : ℂ)

theorem matrix_norm {x : ℝ} (hx : 3 ≤ t x^2) :
    ‖q.alpha x‖^2 - ‖q.beta x‖^2 = q.nrd x := by
  rw [beta,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    Real.sq_sqrt (sub_nonneg.mpr hx),Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,alpha]
  linear_combination -1/4 * q.split x

/-- A noncentral quaternion at a compact place has absolute trace below two. -/
theorem compact_trace {x : ℝ} (hx : t x^2 < 3) (unit : q.nrd x = 1)
    (ns : ¬(q.b x = 0 ∧ q.c x = 0 ∧ q.d x = 0)) : |q.trace x| < 2 := by
  have pos : 0 < q.axis x^2 + (3-t x^2)*(q.c x^2 + q.d x^2) := by
    have hp := sub_pos.mpr hx
    by_cases c : q.c x = 0
    · by_cases d : q.d x = 0
      · have b : q.b x ≠ 0 := fun e => ns ⟨e,c,d⟩
        simp [axis,c,d]
        positivity
      · positivity
    · positivity
  have s := q.split x
  rw [unit] at s
  nlinarith only [pos,s,sq_abs (q.trace x),abs_nonneg (q.trace x)]

#print axioms matrix_norm
#print axioms trace_congruent
#print axioms compact_trace
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
