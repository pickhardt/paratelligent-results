import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact arithmetic for the 24-step radial eigenfunction recurrence.
All coefficient numerators in the state have a common denominator.
The Boolean flag records bounds on all coefficients seen so far. -/

namespace Bolza.Radial
set_option maxHeartbeats 2000000

def scaleL : ℤ := 10^25
def scaleA : ℤ := 10^26
def k (m n : ℕ) : ℤ := (n:ℤ)*(m+n)

structure State where
  curr : ℤ
  prev : ℤ
  den : ℤ
  ok : Bool

def limit (a d : ℤ) := decide (|a| ≤ 20*d)

def state (l : ℤ) (m : ℕ) (a : ℤ) : ℕ → State
  | 0 => ⟨a,0,scaleA,limit a scaleA⟩
  | n+1 =>
    let p := state l m a n
    let u := k m (n+1) * scaleL
    let v := (2*k m n * scaleL-l)*p.curr - k m (n-1)*scaleL*p.prev
    ⟨v,u*p.curr,u*p.den,p.ok && limit v (u*p.den)⟩

def check (l : ℤ) (m : ℕ) (a : ℤ) : Bool :=
  let p := state l m a 25
  p.ok && decide (m ≤ 40) && decide (2*|p.curr| ≤ p.den) && decide (2*|p.prev| ≤ p.den)

noncomputable section
def eigen (l : ℤ) : ℝ := (l:ℝ)/scaleL

variable (l : ℤ) (m : ℕ) (a : ℤ)

def coeff (n : ℕ) : ℝ := ((state l m a n).curr:ℝ)/(state l m a n).den

theorem denPos (n : ℕ) : 0 < ((state l m a n).den:ℝ) := by
  induction n with
  | zero => norm_num [state,scaleA]
  | succ n ih =>
    simp only [state,k,Int.cast_mul,Int.cast_natCast]
    have s : 0 < (scaleL:ℝ) := by norm_num [scaleL]
    positivity

theorem prev (n : ℕ) :
    ((state l m a (n+1)).prev:ℝ)/(state l m a (n+1)).den = coeff l m a n := by
  have h : (0:ℝ) < (k m (n+1):ℝ)*(scaleL:ℝ) := by
    unfold k scaleL; push_cast; positivity
  simp only [state,coeff,Int.cast_mul]
  exact mul_div_mul_left _ _ h.ne'

theorem recurrence (n : ℕ) :
    (k m (n+1):ℝ) * coeff l m a (n+1) =
      (2*(k m n:ℝ)-eigen l)*coeff l m a n - (k m (n-1):ℝ)*coeff l m a (n-1) := by
  have e : (k m (n-1):ℝ)*coeff l m a (n-1) =
      (k m (n-1):ℝ) * (((state l m a n).prev:ℝ)/(state l m a n).den) := by
    cases n with
    | zero => simp [k]
    | succ n => rw [prev, Nat.succ_sub_one]
  rw [e]
  have h := denPos l m a n
  have h₁ : 0 < (k m (n+1):ℝ) := by unfold k; push_cast; positivity
  have h₂ : 0 < (scaleL:ℝ) := by norm_num [scaleL]
  simp only [coeff,eigen,state,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  field_simp
  ring

theorem initial : coeff l m a 0 = (a:ℝ)/scaleA := by rfl

theorem checked {n : ℕ} (ok : (state l m a n).ok = true) :
    ∀ j ≤ n, |coeff l m a j| ≤ 20 := by
  have last (r : ℕ) (h : limit (state l m a r).curr (state l m a r).den = true) :
      |coeff l m a r| ≤ 20 := by
    rw [coeff,abs_div,abs_of_pos (denPos l m a r),div_le_iff₀ (denPos l m a r)]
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

theorem checks (ok : check l m a = true) :
    (∀ j ≤ 24, |coeff l m a j| ≤ 20) ∧ m ≤ 40 ∧
      |coeff l m a 25| ≤ 1/2 ∧ |coeff l m a 24| ≤ 1/2 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨all,mh⟩,u⟩,v⟩ := ok
  have h := denPos l m a 25
  refine ⟨fun j hj => checked l m a all j (by omega),mh,?_,?_⟩
  · rw [coeff,abs_div,abs_of_pos h,div_le_div_iff₀ h (by norm_num),mul_comm,one_mul]
    exact_mod_cast u
  · rw [← prev l m a 24,abs_div,abs_of_pos h,div_le_div_iff₀ h (by norm_num),mul_comm,one_mul]
    exact_mod_cast v

end
end Bolza.Radial
