import IJetBinomial
import IJetDiff

/-! # Exact normalization of the spectral weights

The two powers of the metric frame have canceled before taking
the finite difference. This comparison is valid at every order. -/
namespace Bolza.Crossing.Moment
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

theorem count_pos (i : ℕ) : 0 < count i := by
  unfold count
  exact_mod_cast Nat.choose_pos (show i ≤ 2*i+2 by omega)

theorem factor_cancel (i : ℕ) :
    factor i / 2^i = 1 / (count i * (i.factorial : ℝ)) := by
  have H : count i * (i.factorial : ℝ) * ((i+2).factorial : ℝ) = ((2*i+2).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ 2*i+2 by omega)
    rw [show 2*i+2-i = i+2 by omega] at h
    unfold count
    exact_mod_cast h
  rw [factor_factorial,← H]
  have := count_pos i
  field_simp
  ring

theorem column_cancel (i k : ℕ) (hk : k ≤ i) :
    ((2*i+2).choose k : ℝ) * column i k * ((i:ℝ)+1) =
    count i * ((i+1).choose k : ℝ)^2 * ((i-k:ℕ)+1 : ℝ) := by
  have e : count i * (i.choose k : ℝ) =
      ((2*i+2).choose k : ℝ) * ((2*i+2-k).choose (i-k) : ℝ) := by
    unfold count
    exact_mod_cast Nat.choose_mul (show i ≤ 2*i+2 by omega) hk
  have b : (i.choose k : ℝ) * ((i:ℝ)+1) =
      ((i+1).choose k : ℝ) * ((i-k:ℕ)+1 : ℝ) := by
    have u := Nat.choose_mul_succ_eq i k
    rw [show i+1-k = i-k+1 by omega] at u
    exact_mod_cast u
  unfold column
  linear_combination
    (count i * ((i+1).choose k : ℝ)) * b -
    (((i+1).choose k : ℝ) * ((i:ℝ)+1)) * e

theorem fac_eq (i : ℕ) : fac i = (i.factorial:ℝ)^2 * ((i:ℝ)+1) := by
  rw [fac,Nat.factorial_succ]
  push_cast
  ring

theorem match_weight (i k : ℕ) (hk : k ≤ i) :
    (factor i / 2^i)^2 * ((-1:ℝ)^i * count i) * fac i * column i k * (-1:ℝ)^k /
      fac (i-k) = weight i (i-k) := by
  have a := count_pos i
  have b : (0:ℝ) < ((2*i+2).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (show k ≤ 2*i+2 by omega)
  have s : (-1:ℝ)^i * (-1:ℝ)^k = (-1:ℝ)^(i-k) := by
    rw [← pow_add,show i+k = i-k+2*k by omega,pow_add,pow_mul]
    norm_num
  rw [factor_cancel,weight,Nat.sub_sub_self hk,
    Nat.choose_symm_of_eq_add (show i+1 = (i-k+1) + k by omega),fac_eq,fac_eq]
  have c : (i.factorial:ℝ) ≠ 0 := by positivity
  have d : ((i-k).factorial:ℝ) ≠ 0 := by positivity
  have e := column_cancel i k hk
  have g : ((i-k:ℕ):ℝ)+1 ≠ 0 := by positivity
  have f := congrArg₂ (· * ·) s e
  have g2 : (i:ℝ)-k+1 ≠ 0 := by rwa [← Nat.cast_sub hk]
  rw [Nat.cast_sub hk] at f
  field_simp [a.ne',b.ne',c,d,g2]
  linear_combination (count i * (i.factorial:ℝ)^2 * ((i-k).factorial:ℝ)^2) * f

#print axioms match_weight
end
end Bolza.Crossing.Moment
