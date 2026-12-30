import HSMajor

/-! # The two hypergeometric block series

After dividing (3.111) by z² these are the blocks (2.37) and
(2.39), respectively. We use the eigenvalue variable in the second
block, writing the paired factors (Δ+k)(1−Δ+k) as λ+k(k+1).
-/
namespace Klein.KMP.Normal
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

def D (i : ℕ) (z : ℂ) := ∑' j, (discrete (i+j) i : ℂ)*z^(i+j)
def T (x : ℝ) (z : ℂ) :=
  1/(1-z)^2 * ∑' a, (P x a : ℂ)*(z/(z-1))^a

theorem expandT {x : ℝ} (hx : 0 ≤ x) (ht : AtThird x)
    {z : ℂ} (hz : ‖z‖ ≤ 1/4) :
    HasSum (fun m => (crossed m x:ℂ)*z^m) (T x z) := by
  let f (p : ℕ × ℕ) := (bin p.1 p.2 : ℂ) * z^p.2 * ((P x p.1 : ℂ) * (-z)^p.1)
  have sf : Summable f := Summable.of_norm_bounded _ (bound_sum hx ht).summable
    (fun p => bound_one hx hz p.1 p.2)
  have row (i : ℕ) : HasSum (fun j => f (i,j))
      (1/(1-z)^2 * ((P x i:ℂ)*(z/(z-1))^i)) := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (i+1)
      (hz.trans_lt (by norm_num))).mul_right ((P x i:ℂ)*(-z)^i)
    have e : 1/(1-z)^(i+1+1)*((P x i:ℂ)*(-z)^i) =
        1/(1-z)^2*((P x i:ℂ)*(z/(z-1))^i) := by
      rw [show z/(z-1) = -z/(1-z) by rw [← neg_sub z 1,neg_div_neg_eq],div_pow,
        pow_succ,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
      ring
    rw [e] at h
    simpa only [f,bin, Nat.cast_ofNat, Complex.ofReal_natCast] using h
  have v := sf.hasSum.prod_fiberwise row
  have e : T x z = ∑' p,f p := by
    rw [T,← tsum_mul_left]
    exact v.tsum_eq
  rw [e]
  exact (collect sf.hasSum).congr_fun (fun m => collect_crossed x z m)

theorem T_negative (x : ℝ) : T x (-1/2) = 4/9 * (value x : ℂ) := by
  rw [T,value,Complex.ofReal_tsum]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  norm_num

theorem nonnegD (m i : ℕ) : 0 ≤ discrete m i := by
  unfold discrete
  positivity

theorem summableD (i : ℕ) :
    Summable (fun j => discrete (i+j) i * (1/4:ℝ)^(i+j)) := by
  have s := (hasSum_choose_mul_geometric_of_norm_lt_one (i+1)
    (by norm_num : ‖(1/4:ℝ)‖ < 1)).summable.mul_left ((1/4:ℝ)^i)
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (nonnegD _ _) (by positivity)) _ s
  intro j
  have e : discrete (i+j) i ≤ ↑(Nat.choose (j+(i+1)) (i+1)) := by
    rw [discrete,Nat.add_sub_cancel_left,← Nat.choose_symm (show i+1 ≤ j+(i+1) by omega),
      Nat.add_sub_cancel_right,show j+(i+1) = i+j+1 by omega]
    have h : (Nat.choose (i+j+1) j:ℝ) ≤ (Nat.choose (i+j+i+3) j:ℝ) := by
      exact_mod_cast Nat.choose_le_choose j (show i+j+1 ≤ i+j+i+3 by omega)
    have p : (0:ℝ) < Nat.choose (i+j+i+3) j := by
      exact_mod_cast Nat.choose_pos (show j ≤ i+j+i+3 by omega)
    rw [div_le_iff₀ p,sq]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [pow_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity)

theorem D_positive (i : ℕ) :
    D i (1/4) = ↑(∑' j, discrete (i+j) i * (1/4:ℝ)^(i+j)) := by
  rw [D,Complex.ofReal_tsum]
  simp

#print axioms expandT
#print axioms summableD
end
end Klein.KMP.Normal
