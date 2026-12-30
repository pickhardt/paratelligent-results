import SixteenMoments
import Mathlib.Analysis.Calculus.MeanValue

/-! # The first nonconstant Neumann mode on half of a cylinder

The hypotheses record the classical Sturm–Liouville mode in the
coordinate x=t/R and the sign information from the oscillation theorem.
Its flux is weight times the derivative in x. Integrating the flux
equation proves the zero mean and Neumann integration by parts. The
derivative has one sign because the flux decreases up to the nodal
point and increases thereafter, with both endpoint fluxes zero.
-/
namespace Bolza.Tube
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

structure Eigenmode (ξ : ℝ) where
  y : ℝ → ℝ
  q : ℝ → ℝ
  pos : 0 < ξ
  dy : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt y (q x / weight x) x
  dq : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt q (-(R^2*ξ) * (y x * weight x)) x
  left : q 0 = 0
  right : q 1 = 0
  start : 0 < y 0
  finish : y 1 < 0
  node : ∃ c ∈ Ioo (0:ℝ) 1, (∀ x ∈ Icc 0 c, 0 ≤ y x) ∧ (∀ x ∈ Icc c 1, y x ≤ 0)

namespace Eigenmode
variable {ξ : ℝ} (e : Eigenmode ξ)

def a : ℝ := -e.y 1
def f (x : ℝ) := e.y x + e.a

theorem a_pos : 0 < e.a := neg_pos.mpr e.finish
theorem f_right : e.f 1 = 0 := add_neg_cancel _

theorem y_cont : ContinuousOn e.y (Icc 0 1) :=
  fun x hx => (e.dy x hx).continuousAt.continuousWithinAt

theorem q_cont : ContinuousOn e.q (Icc 0 1) :=
  fun x hx => (e.dq x hx).continuousAt.continuousWithinAt

theorem f_cont : ContinuousOn e.f (Icc 0 1) :=
  e.y_cont.add continuousOn_const

theorem df (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt e.f (e.q x / weight x) x := (e.dy x hx).add_const _

theorem q_nonpos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : e.q x ≤ 0 := by
  obtain ⟨c,hc,pre,post⟩ := e.node
  have sign : -(R^2*ξ) ≤ 0 := neg_nonpos.mpr (mul_nonneg (sq_nonneg R) e.pos.le)
  rcases le_total x c with h|h
  · have sub : Icc 0 c ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hc.2.le
    have anti : AntitoneOn e.q (Icc 0 c) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (e.q_cont.mono sub)
        (f' := fun t => -(R^2*ξ) * (e.y t * weight t)) ?_ ?_
      · exact fun t ht => (e.dq t (sub (interior_subset ht))).hasDerivWithinAt
      · exact fun t ht => mul_nonpos_of_nonpos_of_nonneg sign
          (mul_nonneg (pre t (interior_subset ht)) (weight_pos t).le)
    exact (anti ⟨le_rfl,hc.1.le⟩ ⟨hx.1,h⟩ hx.1).trans_eq e.left
  · have sub : Icc c 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hc.1.le
    have mono : MonotoneOn e.q (Icc c 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (e.q_cont.mono sub)
        (f' := fun t => -(R^2*ξ) * (e.y t * weight t)) ?_ ?_
      · exact fun t ht => (e.dq t (sub (interior_subset ht))).hasDerivWithinAt
      · exact fun t ht => mul_nonneg_of_nonpos_of_nonpos sign
          (mul_nonpos_of_nonpos_of_nonneg (post t (interior_subset ht)) (weight_pos t).le)
    exact (mono ⟨h,hx.2⟩ ⟨hc.2.le,le_rfl⟩ hx.2).trans_eq e.right

theorem decreasing : AntitoneOn e.y (Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) e.y_cont
    (f' := fun x => e.q x / weight x) ?_ ?_
  · exact fun x hx => (e.dy x (interior_subset hx)).hasDerivWithinAt
  · exact fun x hx => div_nonpos_of_nonpos_of_nonneg (e.q_nonpos x (interior_subset hx))
      (weight_pos x).le

theorem f_nonneg (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ e.f x :=
  sub_nonneg.mpr (e.decreasing hx ⟨zero_le_one,le_rfl⟩ hx.2)

private theorem flux_integrable :
    IntervalIntegrable (fun x => -(R^2*ξ) * (e.y x * weight x)) volume 0 1 :=
  (continuousOn_const.mul (e.y_cont.mul weight_cont.continuousOn)).intervalIntegrable_of_Icc
    zero_le_one

theorem mean_zero : (∫ x in (0:ℝ)..1, e.y x * weight x) = 0 := by
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := e.q) (fun x hx => e.dq x (by rwa [uIcc_of_le zero_le_one] at hx)) e.flux_integrable
  rw [intervalIntegral.integral_const_mul, e.right, e.left, sub_zero] at eq
  have nz : -(R^2*ξ) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero 2 (by norm_num [R])) e.pos.ne')
  exact (mul_eq_zero.mp eq).resolve_left nz

theorem f_mean : R * (∫ x in (0:ℝ)..1, e.f x * weight x) = e.a * Real.sinh R := by
  have iy := (e.y_cont.mul weight_cont.continuousOn).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have iw : IntervalIntegrable (fun x => e.a * weight x) volume 0 1 :=
    (continuous_const.mul weight_cont).intervalIntegrable _ _
  simp only [f, add_mul]
  rw [intervalIntegral.integral_add iy iw, e.mean_zero, zero_add,
    intervalIntegral.integral_const_mul, mul_left_comm R]
  simpa only [moment, pow_zero, one_mul] using congrArg (e.a * ·) moment_zero

theorem weak (g g' : ℝ → ℝ)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt g (g' x) x)
    (hc : ContinuousOn g' (Icc 0 1)) :
    (∫ x in (0:ℝ)..1, e.q x * g' x) =
      R^2 * ξ * (∫ x in (0:ℝ)..1, (e.f x-e.a) * g x * weight x) := by
  have i := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := e.q) (v := g)
    (fun x hx => e.dq x (by rwa [uIcc_of_le zero_le_one] at hx))
    (fun x hx => hg x (by rwa [uIcc_of_le zero_le_one] at hx))
    e.flux_integrable (hc.intervalIntegrable_of_Icc zero_le_one)
  have order (x : ℝ) : -(R^2*ξ) * (e.y x * weight x) * g x =
      -(R^2*ξ) * ((e.f x-e.a) * g x * weight x) := by
    unfold f
    ring
  simp only [order, e.left, e.right, zero_mul, sub_zero, zero_sub,
    intervalIntegral.integral_const_mul] at i
  rw [neg_mul, neg_neg] at i
  exact i

#print axioms mean_zero
#print axioms f_mean
#print axioms f_nonneg
#print axioms weak
end Eigenmode
end
end Bolza.Tube
