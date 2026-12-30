import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Two intersections of distinct short curves give three geodesic
arcs in the universal cover. The two cosine laws have opposite angular
terms because the last two arcs point in opposite directions. -/
namespace Klein.Pf.Homology
open Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

theorem length_margin : cosh 2.275 ^ 2 < cosh 3.92932 := by
  have a : exp 0.62068 ≤ 1.9 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 6 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : 21 ≤ exp 3.92932 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have h : 10 < cosh 3.92932 := by
    rw [cosh_eq]
    linarith only [exp_pos (-3.92932),b]
  have c : cosh 4.55 ≤ 1.9 * cosh 3.92932 := by
    have e := mul_le_mul_of_nonneg_left a (exp_pos 3.92932).le
    rw [← exp_add,show (3.92932:ℝ) + 0.62068 = 4.55 by norm_num] at e
    have d := exp_le_exp.mpr (show (-4.55:ℝ) ≤ -3.92932 by norm_num)
    rw [cosh_eq,cosh_eq]
    linarith only [e,d,exp_pos (-3.92932)]
  rw [show (4.55:ℝ) = 2*2.275 by norm_num, cosh_two_mul,sinh_sq] at c
  linarith

private theorem twice (b c : ℝ) :
    sinh b + sinh c = 2 * sinh ((b+c)/2) * cosh ((b-c)/2) := by
  let u := (b+c)/2
  let v := (b-c)/2
  calc
    _ = sinh (u+v) + sinh (u-v) := by
      rw [show u+v = b by unfold u v; ring,show u-v = c by unfold u v; ring]
    _ = _ := by rw [sinh_add,sinh_sub]; unfold u v; ring

theorem angle_cancel {S a b c z : ℝ} (hb : 0 < b) (hc : 0 < c)
    (left : cosh S ≤ cosh a * cosh b - sinh a * sinh b * z)
    (right : cosh S ≤ cosh a * cosh c + sinh a * sinh c * z) :
    cosh S * cosh ((b-c)/2) ≤ cosh a * cosh ((b+c)/2) := by
  have u := mul_le_mul_of_nonneg_right left (sinh_pos_iff.mpr hc).le
  have v := mul_le_mul_of_nonneg_right right (sinh_pos_iff.mpr hb).le
  have t : cosh S * (sinh b + sinh c) ≤ cosh a * sinh (b+c) := by
    rw [sinh_add]
    linarith only [u,v]
  have e : sinh (b+c) = 2 * sinh ((b+c)/2) * cosh ((b+c)/2) := by
    calc
      _ = sinh ((b+c)/2+(b+c)/2) := congrArg sinh (by ring)
      _ = _ := by rw [sinh_add]; ring
  rw [twice,e] at t
  have pos := sinh_pos_iff.mpr (show 0 < (b+c)/2 by linarith)
  apply le_of_mul_le_mul_left _ pos
  linarith only [t]

def ArcData (S p q : ℝ) : Prop :=
  ∃ a b c z : ℝ, 0 ≤ a ∧ 2*a ≤ p ∧ 0 < b ∧ 0 < c ∧ b+c = q ∧
    cosh S ≤ cosh a * cosh b - sinh a * sinh b * z ∧
    cosh S ≤ cosh a * cosh c + sinh a * sinh c * z

private theorem mono {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) : cosh x ≤ cosh y := by
  rw [cosh_le_cosh,abs_of_nonneg a,abs_of_nonneg (a.trans b)]
  exact b

theorem exclude_arcs {S p q : ℝ} (sys : 3.92932 ≤ S) (hp : p ≤ 4.55) (hq : q ≤ 4.55) :
    ¬ ArcData S p q := by
  rintro ⟨a,b,c,z,ha,ap,hb,hc,e,l,r⟩
  have x := mono ha (show a ≤ 2.275 by linarith)
  have y := mono (show 0 ≤ (b+c)/2 by linarith) (show (b+c)/2 ≤ 2.275 by linarith)
  have h : cosh S ≤ cosh 2.275 ^ 2 := by
    rw [sq]
    exact (le_mul_of_one_le_right (cosh_pos S).le (one_le_cosh ((b-c)/2))).trans
      ((angle_cancel hb hc l r).trans (mul_le_mul x y (cosh_pos _).le (cosh_pos _).le))
  exact not_le_of_gt length_margin ((mono (by norm_num) sys).trans h)

#print axioms length_margin
#print axioms angle_cancel
#print axioms exclude_arcs
end Klein.Pf.Homology
