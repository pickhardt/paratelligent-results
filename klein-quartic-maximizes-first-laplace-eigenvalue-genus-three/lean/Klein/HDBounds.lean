import BoxReference
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
/-! # The two scales in the triangle calculation

At the regular heptagon all six cuff half-lengths are 4d. A triangle
half-trace contains one positive summand for the sum of the three
displacements and one for each single sign change. Two thresholds
suffice to exclude every extraneous winding. -/
namespace Klein.Pants
open Real Fix
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

open private Klein.Box.le_interval from BoxReference

def seam (d : ℝ) := cosh (4*d) / (cosh (4*d)-1)
def diag (d : ℝ) := sqrt ((seam d + 1)/2)
def offDiag (d : ℝ) := sqrt ((seam d - 1)/2)

def sumTrace (d v w z : ℝ) :=
  diag d ^3 * cosh ((v+w+z)/2) + diag d * offDiag d ^2 *
    (cosh ((-v+w+z)/2) + cosh ((v-w+z)/2) + cosh ((v+w-z)/2))

structure Scale (d : ℝ) : Prop where
  lo : 0.49199328 ≤ d
  hi : d ≤ 0.49199329

namespace Scale
variable {d : ℝ} (s : Scale d)
include s

theorem pos : 0 < d := by linarith only [s.lo]

theorem cap : cosh (4*d) ≤ 3.65 := by
  have z : cosh 1.968 ≤ 3.65 := by
    have e := Klein.Box.le_interval (B.rat_has 1968 1000).cosh
      (B.rat_has 365 100) (by decide +kernel)
    convert e using 2 <;> norm_num
  refine le_trans (cosh_le_cosh.mpr ?_) z
  rw [abs_of_pos (by linarith only [s.lo] : 0 < 4*d),abs_of_pos (by norm_num : (0:ℝ) < 1.968)]
  linarith only [s.hi]

theorem small : 2.88 ≤ cosh (7*d/2) := by
  have z : 2.88 ≤ cosh 1.721 := by
    have e := Klein.Box.le_interval (B.rat_has 288 100)
      (B.rat_has 1721 1000).cosh (by decide +kernel)
    convert e using 2 <;> norm_num
  refine le_trans z (cosh_le_cosh.mpr ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1.721)]
  exact le_trans (by linarith only [s.lo]) (le_abs_self _)

theorem large : 20 ≤ cosh (15*d/2) := by
  have z : 20 ≤ cosh 3.689 := by
    have e := Klein.Box.le_interval (B.rat_has 20 1)
      (B.rat_has 3689 1000).cosh (by decide +kernel)
    convert e using 2 <;> norm_num
  refine le_trans z (cosh_le_cosh.mpr ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 3.689)]
  exact le_trans (by linarith only [s.lo]) (le_abs_self _)

theorem coefficients : 1.29 ≤ diag d ^3 ∧ 0.20 ≤ diag d * offDiag d ^2 := by
  have p : 1 < cosh (4*d) := by
    rw [← cosh_zero,cosh_lt_cosh,abs_zero]
    exact abs_pos.mpr (by linarith only [s.lo])
  have z : 1.377 ≤ seam d := by
    apply (le_div_iff₀ (sub_pos.mpr p)).mpr
    linarith only [s.cap]
  have a : 1.09 ≤ diag d := le_sqrt_of_sq_le (by linarith only [z])
  have b : 0.43 ≤ offDiag d := le_sqrt_of_sq_le (by linarith only [z])
  constructor
  · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) a 3)
  · exact le_trans (by norm_num) (mul_le_mul a (pow_le_pow_left₀ (by norm_num) b 2)
      (by norm_num) (by linarith only [a]))

theorem cut {v w z : ℝ} (h : sumTrace d v w z = cosh (4*d)) :
    |v+w+z| < 7*d ∧ |v| < 11*d ∧ |w| < 11*d ∧ |z| < 11*d := by
  let S := v+w+z
  have lo := mul_le_mul_of_nonneg_right s.coefficients.1 (cosh_pos (S/2)).le
  have hi := mul_le_mul_of_nonneg_right s.coefficients.2
    (add_nonneg (add_nonneg (cosh_pos ((-v+w+z)/2)).le
      (cosh_pos ((v-w+z)/2)).le) (cosh_pos ((v+w-z)/2)).le)
  have k : 1.29 * cosh (S/2) + 0.20 * (cosh ((-v+w+z)/2) + cosh ((v-w+z)/2) +
      cosh ((v+w-z)/2)) ≤ 3.65 := (add_le_add lo hi).trans (h.trans_le s.cap)
  have bound : |S| < 7*d := by
    have e : cosh (S/2) < cosh (7*d/2) := by
      linarith only [k,s.small,cosh_pos ((-v+w+z)/2),cosh_pos ((v-w+z)/2),cosh_pos ((v+w-z)/2)]
    rw [cosh_lt_cosh,abs_div,abs_of_pos (by linarith only [s.lo] : 0 < 7*d/2),
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at e
    linarith only [e]
  have each (u : ℝ) (e : cosh u < 20) : |u| < 15*d/2 := by
    have j := cosh_lt_cosh.mp (lt_of_lt_of_le e s.large)
    rwa [abs_of_pos (by linarith only [s.lo] : 0 < 15*d/2)] at j
  have cut := abs_lt.mp bound
  dsimp only [S] at cut
  refine ⟨bound,?_,?_,?_⟩
  all_goals
    apply abs_lt.mpr
    have e := abs_lt.mp (each ((-v+w+z)/2) (by
      linarith only [k,cosh_pos (S/2),cosh_pos ((v-w+z)/2),cosh_pos ((v+w-z)/2)]))
    have f := abs_lt.mp (each ((v-w+z)/2) (by
      linarith only [k,cosh_pos (S/2),cosh_pos ((-v+w+z)/2),cosh_pos ((v+w-z)/2)]))
    have g := abs_lt.mp (each ((v+w-z)/2) (by
      linarith only [k,cosh_pos (S/2),cosh_pos ((-v+w+z)/2),cosh_pos ((v-w+z)/2)]))
    constructor <;> linarith only [cut,e,f,g]

end Scale
end
end Klein.Pants

namespace Klein.Pants
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def key (k j : ℕ) : ℤ := if j=k then 1 else -1
def displacement (d : ℝ) (m : ℤ) := d + (m:ℝ)*(4*d)

theorem Scale.choices {d : ℝ} (s : Scale d) {m : ℤ} (odd : Odd m)
    (h : |displacement d m| < 11*d) : m = 1 ∨ m = -1 := by
  obtain ⟨u,e⟩ := odd
  obtain ⟨a,b⟩ := abs_lt.mp h
  unfold displacement at a b
  have lo : (-3:ℤ) < m := by
    have r : (-3:ℝ)*d < (m:ℝ)*d := by linarith only [a]
    exact_mod_cast (lt_of_mul_lt_mul_right r s.pos.le)
  have hi : m < (3:ℤ) := by
    have r : (m:ℝ)*d < (3:ℝ)*d := by linarith only [b,s.pos]
    exact_mod_cast (lt_of_mul_lt_mul_right r s.pos.le)
  omega

theorem Scale.one {d : ℝ} (s : Scale d) (r : ℕ → ℤ)
    (odd : ∀ j < 3, Odd (r j))
    (h : sumTrace d (displacement d (r 0)) (displacement d (r 1)) (displacement d (r 2)) =
      cosh (4*d)) : ∃ k : Fin 3, ∀ j < 3, r j = key k.val j := by
  obtain ⟨small,A,B,C⟩ := s.cut h
  rw [abs_lt] at small
  have a := s.choices (odd 0 (by decide)) A
  have b := s.choices (odd 1 (by decide)) B
  have c := s.choices (odd 2 (by decide)) C
  have cases : (r 0 = 1 ∧ r 1 = -1 ∧ r 2 = -1) ∨
      (r 0 = -1 ∧ r 1 = 1 ∧ r 2 = -1) ∨
      (r 0 = -1 ∧ r 1 = -1 ∧ r 2 = 1) := by
    rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
    all_goals
      first
      | solve | simp [a,b,c]
      | simp only [displacement,a,b,c, Int.cast_neg, Int.cast_one] at small
        exfalso
        linarith only [small,s.pos]
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · refine ⟨0,?_⟩
    intro j hj
    interval_cases j <;> simp [key,a,b,c]
  · refine ⟨1,?_⟩
    intro j hj
    interval_cases j <;> simp [key,a,b,c]
  · refine ⟨2,?_⟩
    intro j hj
    interval_cases j <;> simp [key,a,b,c]

#print axioms Scale.one
end
end Klein.Pants
