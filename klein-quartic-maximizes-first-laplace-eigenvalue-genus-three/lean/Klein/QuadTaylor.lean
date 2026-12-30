import QuadAlgebra
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.Exponential

/-! A polynomial majorant of the denominator of the Fermi correction. -/
namespace Klein.Quad
open Real Finset
set_option maxHeartbeats 1800000

theorem upperExpAbs {z : ℝ} {n : ℕ} (b : |z| / (n.succ:ℝ) ≤ 1/2) :
    Real.exp z ≤ (∑ m ∈ range n, z^m/(m.factorial:ℝ)) + |z|^n / (n.factorial:ℝ) * 2 := by
  have hxc : ‖(z:ℂ)‖ / n.succ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact b
  have ext : |Real.exp z - ∑ m ∈ range n, z^m/(m.factorial:ℝ)| ≤
      |z|^n / n.factorial * 2 := by
    convert Complex.exp_bound' (n:=n) hxc using 2 <;> norm_cast
  linarith [(abs_le.mp ext).2]

def S : ℤ := 1000000000000000
def R (n : ℕ) : ℤ := n.factorial * S^n
def z₁ : Poly := [0,5026548246000000,500000000000000]
def z₀ : Poly := [0,0,500000000000000]
def partialP (z : Poly) : ℕ → Poly
  | 0 => [1]
  | n+1 => plus (sc (((n:ℤ)+1)*S) (partialP z n)) (powP z (n+1))
def upperP (z : Poly) (n : ℕ) := plus (partialP z n) (powP z n)
def U := plus (upperP z₁ 60) (upperP z₀ 60)

theorem sPos : 0 < (S : ℝ) := by norm_num [S]
theorem rPos (n : ℕ) : 0 < (R n : ℝ) := by
  unfold R
  push_cast
  exact mul_pos (by positivity) (pow_pos sPos _)

theorem evalPartial (z : Poly) (n : ℕ) (x : ℝ) :
    ev (partialP z n) x = (R n:ℝ) * ∑ m ∈ range (n+1), (ev z x / S)^m/m.factorial := by
  induction n with
  | zero => simp [partialP,R,ev]
  | succ n ih =>
    rw [partialP,evalPlus,evalSc,evalPow,ih,sum_range_succ _ (n+1)]
    have hs := sPos
    have hf : 0 < (n.factorial:ℝ) := by positivity
    unfold R
    rw [Nat.factorial_succ, pow_succ S, div_pow]
    push_cast
    field_simp; ring


theorem majorant (z : Poly) (n : ℕ) (x : ℝ)
    (evenN : Even n) (hi : |ev z x / S| / (n.succ:ℝ) ≤ 1/2) :
    (R n:ℝ) * exp (ev z x / S) ≤ ev (upperP z n) x := by
  have up := upperExpAbs hi
  rw [evenN.pow_abs] at up
  apply (mul_le_mul_of_nonneg_left up (rPos n).le).trans
  rw [upperP,evalPlus,evalPartial,evalPow,sum_range_succ]
  have h : (R n:ℝ) * ((ev z x / S)^n / (n.factorial:ℝ)) = ev z x ^ n := by
    have hs := sPos
    have hf : 0 < (n.factorial:ℝ) := by positivity
    unfold R
    push_cast
    field_simp; ring
  linarith

noncomputable def scale : ℝ := π*(4/5)

theorem denominator {x : ℝ} (hx : 0 < x) (hu : x ≤ 4) :
    (R 60:ℝ) * (exp (x^2/2 + 2*(scale*x)) + exp (x^2/2)) ≤ ev U x := by
  have e₁ : ev z₁ x / S = x^2/2 + (5026548246000000/1000000000000000)*x := by
    norm_num [z₁,ev,S]; ring
  have e₀ : ev z₀ x / S = x^2/2 := by norm_num [z₀,ev,S]; ring
  have up : x^2 ≤ 16 := by nlinarith
  have le : x^2/2 + 2*(scale*x) ≤ ev z₁ x / S := by
    rw [e₁,scale]
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hx.le]
  rw [U,evalPlus,mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr le) (rPos 60).le).trans
    apply majorant
    · exact ⟨30,rfl⟩
    · rw [e₁,abs_of_nonneg (by positivity)]; norm_num; linarith
  · rw [← e₀]
    apply majorant
    · exact ⟨30,rfl⟩
    · rw [e₀,abs_of_nonneg (by positivity)]; norm_num; linarith

/-- Clear denominators before testing the correction polynomial. -/
def difference (p q : Poly) (D E : ℤ) : Poly :=
  plus (sc (2*E*R 60) (even p)) (sc (-D) (mul q U))

private theorem transfer {r v u d e p q : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hd : 0 < d) (he : 0 < e) (hp : 0 ≤ p) (hu : r*v ≤ u)
    (test : 0 ≤ 2*e*r*p + -d*(q*u)) : d*q*v ≤ 2*e*p := by
  rcases le_total q 0 with h|h
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hd.le h) hv.le) (by positivity)
  · apply le_of_mul_le_mul_left _ hr
    linarith only [test,mul_le_mul_of_nonneg_left hu (mul_nonneg hd.le h)]

theorem correction {p q : Poly} {D E : ℤ}
    (hd : 0 < D) (he : 0 < E)
    (hp : Signs.check 12 p = true)
    (test : Signs.check 4 (argument (difference p q D E)) = true)
    (x : ℝ) (hx : 0 < x) (hu : x ≤ 4) :
    (D:ℝ) * ev q x * (exp (x^2/2 + 2*(scale*x)) + exp (x^2/2)) ≤
      2*(E:ℝ)*ev p (x^2) := by
  have a := interval test hx hu
  rw [difference,evalPlus,evalSc,evalSc,evalEven,evalMul] at a
  push_cast at a
  exact transfer (rPos 60) (add_pos (exp_pos _) (exp_pos _))
    (by exact_mod_cast hd) (by exact_mod_cast he) (pos hp (sq_nonneg _)) (denominator hx hu) a

end Klein.Quad
