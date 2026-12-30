import RHurwitz
import RCubic
import RSU

/-! One integral quaternion determines all archimedean places.
At the split place it acts on the disk. At the other two places its
norm is positive definite. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

theorem IntegralCubic.transfer {f : ℝ → ℝ} (h : IntegralCubic f)
    {x y : ℝ} (hx : cubic x = 0) (hy : cubic y = 0) (v : f x = 0) : f y = 0 := by
  obtain ⟨a,b,c,k⟩ := h
  rw [k x hx] at v
  obtain ⟨rfl,rfl,rfl⟩ := cubic_unique hx a b c v
  rw [k y hy]
  simp

namespace Hurwitz
variable (q : Hurwitz)

theorem unit_at {x y : ℝ} (hx : cubic x = 0) (hy : cubic y = 0) (n : q.nrd x = 1) :
    q.nrd y = 1 :=
  sub_eq_zero.mp ((q.integral_norm.sub IntegralCubic.one).transfer hx hy (sub_eq_zero.mpr n))

/-- The matrix with first row (alpha,beta) and second row
(conjugate beta,conjugate alpha) acts by a disk motion. -/
def Represents (e : ℝ) (f : Motion) : Prop :=
  q.nrd e = 1 ∧ f.origin = q.beta e / conj (q.alpha e) ∧
  f.phase = q.alpha e / conj (q.alpha e)

theorem at_split {e : ℝ} (he : 3 ≤ t e^2) {f : Motion} (h : q.Represents e f) :
    f.halfTraceSq = (q.trace e)^2/4 := by
  rw [f.trace_lift _ _ ((q.matrix_norm he).trans h.1) h.2.1 h.2.2]
  simp only [alpha]
  ring

theorem nonscalar {e x : ℝ} (he : cubic e = 0) (hx : cubic x = 0) {f : Motion}
    (h : q.Represents e f) (ne : f.origin ≠ 0 ∨ f.phase ≠ 1) :
    ¬ (q.b x = 0 ∧ q.c x = 0 ∧ q.d x = 0) := by
  rintro ⟨b,c,d⟩
  have hb := q.ib.transfer hx he b
  have hc := q.ic.transfer hx he c
  have hd := q.id.transfer hx he d
  have beta0 : q.beta e = 0 := by
    rw [beta,hc,hd,show (⟨0,0⟩:ℂ) = 0 by rfl,mul_zero]
  have ae : conj (q.alpha e) = q.alpha e := by
    apply Complex.ext <;> simp [alpha,axis,hb,hc,hd]
  have an : q.alpha e ≠ 0 := by
    intro a
    have m := f.unit
    simp [h.2.2,a] at m
  rcases ne with ho|hp
  · exact ho (by rw [h.2.1,beta0,zero_div])
  · exact hp (by rw [h.2.2,ae,div_self an])

theorem trace_poly {e : ℝ} (he : cubic e = 0) (n : q.principal.nrd e = 1) :
    ∃ a b c : ℤ, (∀ x : ℝ, cubic x = 0 → q.principal.trace x = (a:ℝ)+b*x+c*x^2) ∧
      (7 ∣ (a+2*b+4*c-2)) ∧ (7 ∣ (b+4*c)) := by
  obtain ⟨i,j,k,w⟩ := q.integral_norm
  obtain ⟨a,b,c,h,l,m⟩ := reduce_trace (-i) (-j) (-k)
  refine ⟨a,b,c,fun x hx => ?_,l,m⟩
  rw [q.trace_congruent x (q.principal.unit_at he hx n),w x hx,←h x hx]
  push_cast
  ring

#print axioms trace_poly
#print axioms nonscalar
#print axioms at_split
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
