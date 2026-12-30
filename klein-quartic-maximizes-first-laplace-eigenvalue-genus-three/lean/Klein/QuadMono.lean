import QuadRaw
import QuadIntegral
import QuadCompose
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Decrease of the three geometric weights

The two variable factors are t/sinh(t/2) and g(z)/exp(z/2), where
z = 16t²/25. Both are decreasing on the relevant interval. In order to
multiply the inequalities we require positivity at the right endpoint,
as in the trace comparison. The polynomial checks all use the slightly
larger common interval 9.88 < z ≤ 11.88.
-/
namespace Klein.Quad
open Real Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def derivP : Poly → Poly
  | [] => []
  | _::q => plus q (0::derivP q)

def decayP (g : Poly) : Poly := plus g (sc (-2) (derivP g))

noncomputable def weight (g : Poly) (D : ℤ) (t : ℝ) : ℝ :=
  t * (4/5) / sqrt (2*π) * (ev g (16/25*t^2) / (D:ℝ)) /
    exp (16/25*t^2/2) / sinh (t/2)

theorem deriv_ev (p : Poly) (x : ℝ) :
    HasDerivAt (ev p) (ev (derivP p) x) x := by
  induction p with
  | nil =>
    simpa only [derivP,ev] using (hasDerivAt_const x (0:ℝ))
  | cons a p ih =>
    have h := ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)
    rw [derivP,evalPlus,ev]
    simpa only [ev,Int.cast_zero,zero_add,one_mul] using h

theorem damped_deriv (g : Poly) (z : ℝ) :
    HasDerivAt (fun t => ev g t / exp (t/2))
      (-ev (decayP g) z / (2*exp (z/2))) z := by
  have hd := (deriv_ev g z).div ((hasDerivAt_id' z).div_const 2).exp (exp_pos _).ne'
  convert hd using 1
  rw [decayP,evalPlus,evalSc]
  push_cast
  have hp := exp_pos (z/2)
  field_simp
  ring

theorem damped_le (g : Poly) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ z : ℝ, a ≤ z → z ≤ b → 0 ≤ ev (decayP g) z) :
    ev g b / exp (b/2) ≤ ev g a / exp (a/2) := by
  have hm : AntitoneOn (fun t => ev g t / exp (t/2)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t _ => (damped_deriv g t).continuousAt.continuousWithinAt
    · exact fun t _ => (damped_deriv g t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(damped_deriv g t).deriv]
      obtain ⟨l,u⟩ := interior_subset ht
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h t l u)) (by positivity)
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private theorem sinh_le_mul (x : ℝ) (hx : 0 ≤ x) : sinh x ≤ x * cosh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun z => z*cosh z - sinh z) (t*sinh t) t := by
    intro t
    convert ((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t) using 1
    ring
  have hm := monotone_of_hasDerivAt_nonneg hd (by
    intro t
    rcases le_total 0 t with k | k
    · exact mul_nonneg k (sinh_nonneg_iff.mpr k)
    · exact mul_nonneg_of_nonpos_of_nonpos k (sinh_nonpos_iff.mpr k))
  have u := hm hx
  simpa only [zero_mul,sinh_zero,sub_zero,sub_nonneg] using u

theorem ratio_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y / sinh (y/2) ≤ x / sinh (x/2) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun z => z / sinh (z/2))
      ((sinh (t/2) - (t/2)*cosh (t/2)) / (sinh (t/2))^2) t := by
    intro t ht
    convert (hasDerivAt_id' t).div ((hasDerivAt_id' t).div_const 2).sinh
      (sinh_pos_iff.mpr (by positivity : 0 < t/2)).ne' using 1
    ring
  have hm : AntitoneOn (fun z : ℝ => z / sinh (z/2)) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hd t ht').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sinh_le_mul _ (by positivity)))
        (sq_nonneg _)
  exact hm hx (hx.trans_le hxy) hxy

theorem weight_antitone {g : Poly} {D : ℤ} {x y : ℝ}
    (hD : 0 < D) (hx : 0 < x) (hxy : x ≤ y) (hy : 0 < weight g D y)
    (h : ∀ z : ℝ, 16/25*x^2 ≤ z → z ≤ 16/25*y^2 → 0 ≤ ev (decayP g) z) :
    weight g D y ≤ weight g D x := by
  have hr := ratio_le hx hxy
  have hd := damped_le g (by nlinarith : 16/25*x^2 ≤ 16/25*y^2) h
  let C := (4/5) / sqrt (2*π) / (D:ℝ)
  have hc : 0 < C := by unfold C; positivity
  have e : ∀ t : ℝ, weight g D t =
      (t / sinh (t/2) * C) * (ev g (16/25*t^2) / exp (16/25*t^2/2)) := by
    intro t; unfold weight C; ring
  rw [e] at hy
  rw [e,e]
  have hp : 0 < y := hx.trans_le hxy
  have hs := sinh_pos_iff.mpr (by positivity : 0 < y/2)
  have ht := pos_of_mul_pos_right hy (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hr hc.le) hd ht.le
    (mul_nonneg (div_nonneg hx.le (sinh_nonneg_iff.mpr (by positivity))) hc.le)

private def window : Poly := [9880000000000000,500000000000000]

private theorem checked_decrease {g : Poly} {D : ℤ} {x y : ℝ}
    (hD : 0 < D) (ok : Signs.check 0 (argument (compose window (decayP g))) = true)
    (hx : 3.92932 ≤ x) (hxy : x ≤ y) (hu : y ≤ 4.19) (hy : 0 < weight g D y) :
    weight g D y ≤ weight g D x := by
  apply weight_antitone hD (by linarith) hxy hy
  intro z hz hz'
  have lo : 0 < 2*(z-9.88) := by nlinarith
  have up : 2*(z-9.88) ≤ 4 := by nlinarith
  have sign := composeInterval ok lo up
  rw [show ev window (2*(z-9.88)) / S = z by norm_num [window,ev,S]; ring] at sign
  exact sign

theorem decrease409 {x y : ℝ} (hx : 3.92932 ≤ x) (hxy : x ≤ y) (hu : y ≤ 4.09)
    (hy : 0 < weight g409 gD409 y) : weight g409 gD409 y ≤ weight g409 gD409 x :=
  checked_decrease (by decide) (by decide +kernel) hx hxy (by linarith) hy

theorem decrease412 {x y : ℝ} (hx : 3.92932 ≤ x) (hxy : x ≤ y) (hu : y ≤ 4.12)
    (hy : 0 < weight g412 gD412 y) : weight g412 gD412 y ≤ weight g412 gD412 x :=
  checked_decrease (by decide) (by decide +kernel) hx hxy (by linarith) hy

theorem decrease419 {x y : ℝ} (hx : 3.92932 ≤ x) (hxy : x ≤ y) (hu : y ≤ 4.19)
    (hy : 0 < weight g419 gD419 y) : weight g419 gD419 y ≤ weight g419 gD419 x :=
  checked_decrease (by decide) (by decide +kernel) hx hxy hu hy

#print axioms weight_antitone
#print axioms decrease409
#print axioms decrease412
#print axioms decrease419
end Klein.Quad
