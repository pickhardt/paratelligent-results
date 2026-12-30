import ColumnBalls
import ColumnTransport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The edge expression is interpreted over exact complex numbers.
The check depends on the integer projections only. -/
namespace Klein.Column
open scoped ComplexConjugate
open Finset
noncomputable section
set_option maxHeartbeats 2000000

def ParamOk (p : ℕ → ℂ) := ∀ n : ℕ,
   ‖p n - (Complex.mk ((constant n).1 / (10^48:ℝ)) ((constant n).2 / (10^48:ℝ)))‖ ≤
     1/(10^46:ℝ)

theorem parameter_valid {p : ℕ → ℂ} (h : ParamOk p) (n : ℕ) :
    (Raw.param n).Has (p n) := by
  let z := Complex.mk ((constant n).1 / (10^48:ℝ)) ((constant n).2 / (10^48:ℝ))
  have e : (Raw.param n).center = (D:ℂ)*z := by
    apply Complex.ext <;> norm_num [Raw.center,Raw.param,D,z] <;> ring
  rw [Raw.Has,e,← mul_sub,Complex.norm_mul,Complex.norm_intCast,abs_of_pos positiveD]
  exact (mul_le_mul_of_nonneg_left (h n) positiveD.le).trans (by norm_num [D,Raw.param])

def realization {p : ℕ → ℂ} (h : ParamOk p) : Model where
  K := ℂ
  ok := Raw.Has
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  bar := conj
  div := fun x n => x / ((n:ℂ)+1)
  lit := fun r i => Complex.mk (r:ℝ) (i:ℝ) / (D:ℂ)
  param := p
  ha := fun _ _ _ _ => Raw.Has.add
  hm := fun _ _ _ _ => Raw.Has.mul
  hn := fun _ _ => Raw.Has.neg
  hb := fun _ _ => Raw.Has.bar
  hd := fun _ _ n v => Raw.Has.div v n
  hl := Raw.lit_has
  hp := parameter_valid h

variable {p : ℕ → ℂ}
def exactValue (h : ParamOk p) (a : Ball) : ℂ := a.read (realization h)

variable (h : ParamOk p)

theorem exact_ok (a : Ball) : a.raw.Has (exactValue h a) := a.valid (realization h)

@[simp] theorem exact_add (x y : Ball) :
    exactValue h (x+y) = exactValue h x + exactValue h y :=
  (x+y).value (realization h)

@[simp] theorem exact_mul (x y : Ball) :
    exactValue h (x*y) = exactValue h x * exactValue h y :=
  (x*y).value (realization h)

@[simp] theorem exact_neg (x : Ball) : exactValue h (-x) = -exactValue h x :=
  (-x).value (realization h)

@[simp] theorem exact_bar (x : Ball) : exactValue h x.bar = conj (exactValue h x) :=
  x.bar.value (realization h)

@[simp] theorem exact_div (x : Ball) (n : ℕ) :
    exactValue h (x.div n) = exactValue h x / ((n:ℂ)+1) :=
  (x.div n).value (realization h)

@[simp] theorem exact_lit (r i : ℤ) :
    exactValue h (Ball.lit r i) = Complex.mk (r:ℝ) (i:ℝ) / (D:ℂ) :=
  (Ball.lit r i).value (realization h)

@[simp] theorem exact_param (n : ℕ) :
    exactValue h (Ball.param n) = p n := (Ball.param n).value (realization h)

theorem upper_weight {a : Raw} {x : ℂ} (e : a.Has x) :
    D*‖x‖ ≤ (weight a:ℝ) := by
  have u := norm_sub_norm_le (D*x) a.center
  rw [Complex.norm_mul,Complex.norm_intCast,abs_of_pos positiveD] at u
  rw [weight,Int.cast_add]
  linarith only [u,a.center_le,show ‖D*x-a.center‖ ≤ (a.e:ℝ) from e]

private theorem abs_lower {r s e : ℝ} (h : |r-s| ≤ e) :
    (max 0 (|s|-e))^2 ≤ r^2 := by
  rw [← sq_abs r]
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (abs_nonneg _)
  rw [abs_sub_comm] at h
  exact sub_le_iff_le_add.mpr (by linarith only [abs_sub_abs_le_abs_sub s r,h])

theorem lower_sq {a : Raw} {x : ℂ} (e : a.Has x) :
    (normLower a:ℝ) ≤ (D:ℝ)^2*‖x‖^2 := by
  have nr := (Complex.abs_re_le_norm _).trans e
  have ni := (Complex.abs_im_le_norm _).trans e
  rw [Complex.sub_re] at nr
  rw [Complex.sub_im] at ni
  have eq : (D:ℝ)^2*‖x‖^2 = ‖D*x‖^2 := by
    rw [Complex.norm_mul,Complex.norm_intCast,abs_of_pos positiveD,mul_pow]
  rw [eq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq]
  have z := add_le_add (abs_lower nr) (abs_lower ni)
  simpa only [normLower,Raw.center,Int.cast_add,
    Int.cast_pow,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_abs,
    Int.natCast_natAbs] using z

theorem sum_total (f : ℕ → ℤ) (n : ℕ) :
    (total f n:ℝ) = ∑ k ∈ range n, (f k:ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Int.cast_add,ih,sum_range_succ]

end
end Klein.Column
