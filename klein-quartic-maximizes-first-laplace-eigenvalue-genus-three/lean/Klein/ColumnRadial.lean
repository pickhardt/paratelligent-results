import ColumnRadialCore
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Data.Real.Sqrt

/-! Exact recurrence for the radial trial column. Denominators are positive
and all coefficients in the finite expansion are checked simultaneously. -/
namespace Klein.Column
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def ell : ℝ := (L:ℝ)/D

theorem decimal : 2.67793290664786 < ell ∧ ell < 2.67793290664787 := by
  norm_num [ell,L,D]

theorem Dpos : 0 < (D:ℝ) := by norm_num [D]

def coeff (m k : ℕ) : ℝ := ((state m k).curr:ℝ)/(state m k).den

variable (m : ℕ)
theorem denPos (n : ℕ) : 0 < ((state m n).den:ℝ) := by
  induction n with
  | zero => norm_num [state,D]
  | succ n ih =>
    simp only [state,Int.cast_mul]
    have s : 0 < (k m (n+1):ℝ) := by unfold k; push_cast; positivity
    exact mul_pos (mul_pos s Dpos) ih

theorem prev (n : ℕ) :
    ((state m (n+1)).prev:ℝ)/(state m (n+1)).den = coeff m n := by
  have h : (0:ℝ) < (k m (n+1):ℝ)*(D:ℝ) := by
    unfold k D; push_cast; positivity
  simp only [state,coeff,Int.cast_mul]
  exact mul_div_mul_left _ _ h.ne'

theorem recurrence (n : ℕ) :
    (k m (n+1):ℝ) * coeff m (n+1) =
      (2*(k m n:ℝ)-ell)*coeff m n - (k m (n-1):ℝ)*coeff m (n-1) := by
  have e : (k m (n-1):ℝ)*coeff m (n-1) =
      (k m (n-1):ℝ) * (((state m n).prev:ℝ)/(state m n).den) := by
    cases n with
    | zero => simp [k]
    | succ n => rw [prev, Nat.succ_sub_one]
  rw [e]
  have h := denPos m n
  have h₁ : 0 < (k m (n+1):ℝ) := by unfold k; push_cast; positivity
  have h₂ : 0 < (D:ℝ) := by norm_num [D]
  simp only [coeff,ell,state,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  field_simp
  ring

theorem initial : coeff m 0 = 1 := by norm_num [coeff,state]

theorem checked {n : ℕ} (ok : (state m n).ok = true) :
    ∀ j ≤ n, |coeff m j| ≤ 100 := by
  have last (r : ℕ) (h : limit (state m r).curr (state m r).den = true) :
      |coeff m r| ≤ 100 := by
    rw [coeff,abs_div,abs_of_pos (denPos m r),div_le_iff₀ (denPos m r)]
    rw [abs_eq_max_neg]
    exact_mod_cast of_decide_eq_true h
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact last 0 ok
  | succ n ih =>
    rw [state] at ok
    obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp ok
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl|lt
    · exact last _ v
    · exact ih u _ (Nat.le_of_lt_succ lt)


theorem data_ok : checkData = true := by native_decide

theorem data_lengths : modes.length = 79 ∧ amplitudes.length = 79 ∧ radii.length = 79 :=
  of_decide_eq_true ((Bool.and_eq_true _ _).mp data_ok).1

theorem valid_at (i : ℕ) (hi : i < 79) : valid i = true :=
  List.all_eq_true.mp ((Bool.and_eq_true _ _).mp data_ok).2 i (List.mem_range.mpr hi)

def radius (i : ℕ) := (rad i:ℝ)/D
def magnitude (i : ℕ) := Real.sqrt (((amp i).1 / (D:ℝ))^2 + ((amp i).2 / (D:ℝ))^2)

theorem bounds (i : ℕ) (hi : i < 79) :
    magnitude i ≤ radius i ∧ radius i ≤ 20 ∧ freq i ≤ 68 ∧
    ∀ j ≤ 51, |coeff (freq i) j| ≤ 100 := by
  have v := valid_at i hi
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
  obtain ⟨⟨a,b,c,d⟩,e⟩ := v
  refine ⟨?_,?_,d,checked _ e⟩
  · have n : 0 ≤ radius i := div_nonneg (by exact_mod_cast b) Dpos.le
    apply (Real.sqrt_le_left n).mpr
    rw [radius,div_pow,div_pow,div_pow,← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [sq,sq,sq]
    exact_mod_cast a
  · rw [radius,div_le_iff₀ Dpos]
    exact_mod_cast c

#print axioms bounds
end
end Klein.Column
