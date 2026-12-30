import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Exact rational evaluation of the sine at two endpoints near the
angle subtended by the circular edge of the (2,3,7) triangle. -/
namespace Klein.Column
open Real Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private noncomputable def horner (x : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 1
  | n+1, k => 1 + x * horner x n (k+1) / (k+1:ℕ)

private theorem horner_sum (x : ℂ) (n k : ℕ) :
    (x^k/k.factorial) * horner x n k =
      ∑ j ∈ range (n+1), x^(k+j) / (k+j).factorial := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,sum_range_succ']
    simp only [Nat.add_zero, Nat.add_right_comm k _ 1, Nat.add_assoc]
    have eq : (∑ j ∈ range (n+1), x^(k+(j+1)) / (k+(j+1)).factorial) =
        (x^(k+1)/(k+1).factorial) * horner x n (k+1) := by
      rw [ih]
      exact sum_congr rfl fun j _ => by rw [show k+(j+1)=k+1+j by omega]
    rw [eq,pow_succ,Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

private structure Frac where
  a : ℤ
  b : ℤ
  d : ℕ

private def fixed (r s : ℕ) : ℕ → ℕ → Frac
  | 0,_ => ⟨1,0,1⟩
  | n+1,k =>
    let z := fixed r s n (k+1)
    let d := s*(k+1)*z.d
    ⟨d-r*z.b,r*z.a,d⟩

private theorem coeff (r s n k : ℕ) (hs : 0 < s) :
    let z := fixed r s n k
    0 < z.d ∧ horner ((r:ℂ) / s * Complex.I) n k =
      ((z.a : ℂ)+z.b*Complex.I)/z.d := by
  induction n generalizing k with
  | zero => simp [horner,fixed]
  | succ n ih =>
    have hi := ih (k+1)
    dsimp only at hi
    obtain ⟨h,e⟩ := hi
    simp only [fixed,horner,e]
    constructor
    · positivity
    · push_cast
      have h₁ : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      have h₂ : ((k : ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      have h₃ : ((fixed r s n (k+1)).d : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp [h₁,h₂,h₃]
      ring_nf
      simp [Complex.I_sq] <;> ring

private theorem sine_error (r s : ℕ) (hs : 0 < s) (hr : 10*r ≤ s) :
    let z := fixed r s 31 0
    0 < z.d ∧ |sin ((r:ℝ)/s) - z.b/(z.d:ℝ)| ≤ 1/10^60 := by
  let x : ℂ := (r:ℂ)/s * Complex.I
  have hx : ‖x‖ ≤ 1/10 := by
    simp only [x, norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_natCast]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hs' : 10*(r:ℝ) ≤ s := by exact_mod_cast hr
    linarith
  have q := Complex.exp_bound (le_trans hx (by norm_num)) (n:=32) (by decide)
  have a := horner_sum x 31 0
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,one_div,inv_one,one_mul,Nat.zero_add] at a
  have g := coeff r s 31 0 hs
  refine ⟨g.1,?_⟩
  rw [← a] at q
  have h := (Complex.abs_im_le_norm _).trans q
  have eq : (Complex.exp x).im = sin ((r:ℝ)/s) := by
    simpa [x] using Complex.exp_ofReal_mul_I_im ((r:ℝ)/s)
  rw [Complex.sub_im,eq, show horner x 31 0 = _ from g.2] at h
  simp only [Complex.div_natCast_im,Complex.add_im,Complex.intCast_im,Complex.mul_I_im,
    Complex.intCast_re,zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 32)
    (by positivity)).trans ?_)
  norm_num [Nat.factorial]

theorem sine_limits (r s a b : ℕ) (hs : 0 < s) (hr : 10*r ≤ s)
    (h : let z := fixed r s 31 0
         (a+1 : ℤ)*z.d ≤ z.b*10^60 ∧ z.b*10^60 ≤ (b-1 : ℤ)*z.d) :
    (a : ℝ) / 10^60 ≤ sin ((r:ℝ)/s) ∧ sin ((r:ℝ)/s) ≤ (b:ℝ) / 10^60 := by
  have ⟨d,p⟩ := sine_error r s hs hr
  let z := fixed r s 31 0
  have u : ((a:ℝ)+1)*z.d ≤ (z.b:ℝ)*10^60 := by exact_mod_cast h.1
  have v : (z.b:ℝ)*10^60 ≤ ((b:ℝ)-1)*z.d := by exact_mod_cast h.2
  have lo : ((a:ℝ)+1)/10^60 ≤ (z.b:ℝ)/z.d :=
    (div_le_div_iff₀ (by norm_num) (by exact_mod_cast d)).mpr u
  have up : (z.b:ℝ)/z.d ≤ ((b:ℝ)-1)/10^60 :=
    (div_le_div_iff₀ (by exact_mod_cast d) (by norm_num)).mpr v
  have e := abs_le.mp p
  constructor <;> linarith only [e.1,e.2,lo,up]
end Klein.Column
