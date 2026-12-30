import ColumnCore
import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A realization over ℂ of the exact arithmetic carried by the edge program.
The integer error is a disk radius in units of 10⁻¹²⁶. -/
namespace Klein.Column
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000

theorem positiveD : (0:ℝ) < D := by norm_num [D]

namespace Raw
def center (a : Raw) := Complex.mk (a.r:ℝ) (a.i:ℝ)
def Has (a : Raw) (x : ℂ) : Prop := ‖D*x-a.center‖ ≤ (a.e:ℝ)

theorem center_le (a : Raw) : ‖a.center‖ ≤ (a.size:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [center,size,Int.cast_add]
  rw [← Int.cast_abs,← Int.cast_abs]
  exact_mod_cast (le_of_eq (by simp [Int.natCast_natAbs] :
    |a.r|+|a.i| = (a.r.natAbs:ℤ)+a.i.natAbs))

private theorem floor_bounds (n q : ℤ) (hq : 0 < q) :
    |(n:ℝ) - q * (↑(n / q):ℝ)| ≤ q := by
  have h : (n:ℝ) - q * (↑(n / q):ℝ) = ↑(n%q) := by
    exact_mod_cast (Int.emod_def n q).symm
  rw [h,abs_of_nonneg (Int.cast_nonneg.mpr (Int.emod_nonneg _ hq.ne'))]
  exact Int.cast_le.mpr (Int.emod_lt_of_pos _ hq).le

def rounded (a : Raw) (q : ℤ) : Raw := ⟨a.r/q,a.i/q,a.e/q+3⟩

private theorem round_ok (a : Raw) (q : ℤ) (hq : 0 < q) (x : ℂ)
    (h : ‖q*(D*x)-a.center‖ ≤ (a.e:ℝ)) : (a.rounded q).Has x := by
  have p : (0:ℝ) < q := Int.cast_pos.mpr hq
  have e : ‖a.center - q*(a.rounded q).center‖ ≤ (q:ℝ)+q := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [center,rounded] using
      add_le_add (floor_bounds a.r q hq) (floor_bounds a.i q hq)
  have f := (norm_add_le _ _).trans (add_le_add h e)
  rw [sub_add_sub_cancel,← mul_sub,Complex.norm_mul,Complex.norm_intCast,abs_of_pos p] at f
  apply le_of_mul_le_mul_left _ p
  change _ ≤ (q:ℝ) * (↑(a.e/q+3):ℝ)
  push_cast
  linarith only [f,(abs_le.mp (floor_bounds a.e q hq)).2]

variable {a b : Raw} {x y : ℂ}

theorem Has.add (h : a.Has x) (k : b.Has y) : (a.add b).Has (x+y) := by
  have ce : (a.add b).center = a.center+b.center := by apply Complex.ext <;> simp [Raw.add,center]
  rw [Has,ce,mul_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add h k).trans_eq (Int.cast_add _ _).symm)

theorem Has.neg (h : a.Has x) : a.neg.Has (-x) := by
  have ce : a.neg.center = -a.center := by apply Complex.ext <;> simp [Raw.neg,center]
  rw [Has,ce,mul_neg,neg_sub_neg,norm_sub_rev]
  exact h

theorem Has.bar (h : a.Has x) : a.bar.Has (conj x) := by
  have ce : a.bar.center = conj a.center := by apply Complex.ext <;> simp [Raw.bar,center]
  have he : (D:ℂ) * conj x - conj a.center = conj (D*x-a.center) := by simp
  rw [Has,ce,he,Complex.norm_conj]
  exact h

theorem Has.div (h : a.Has x) (n : ℕ) : (a.div n).Has (x/((n:ℂ)+1)) := by
  apply round_ok a (n+1) (by omega)
  have e : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  push_cast
  rw [mul_left_comm,mul_div_cancel₀ _ e]
  exact h

theorem Has.mul (h : a.Has x) (k : b.Has y) : (a.mul b).Has (x*y) := by
  let c : Raw := ⟨a.r*b.r-a.i*b.i,a.r*b.i+a.i*b.r,(a.size+a.e)*b.e + b.size*a.e⟩
  have ce : c.center = a.center*b.center := by apply Complex.ext <;> simp [center,c]
  apply round_ok c D (by norm_num [D])
  have ax : ‖D*x‖ ≤ (a.size:ℝ)+a.e := by
    linarith only [norm_sub_norm_le (D*x) a.center,show ‖D*x-a.center‖ ≤ _ from h,center_le a]
  have e : (D:ℂ)*(D*(x*y))-c.center =
      D*x*(D*y-b.center) + b.center*(D*x-a.center) := by rw [ce]; ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_mul,Complex.norm_mul b.center]
  have w := add_le_add
    (mul_le_mul ax k (norm_nonneg _) ((norm_nonneg _).trans ax))
    (mul_le_mul (center_le b) h (norm_nonneg _) ((norm_nonneg _).trans (center_le b)))
  simpa only [c,Int.cast_add,Int.cast_mul] using w

theorem lit_has (r i : ℤ) :
    (lit r i).Has ((Complex.mk (r:ℝ) (i:ℝ))/(D:ℂ)) := by
  rw [Has,mul_div_cancel₀ _ (by norm_num [D] : (D:ℂ) ≠ 0)]
  simp [lit,center]

end Raw
end
end Klein.Column
