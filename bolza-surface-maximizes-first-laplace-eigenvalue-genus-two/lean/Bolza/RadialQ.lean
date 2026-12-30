import Mathlib.Data.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
/-!
The three holomorphic polynomials of the Q_minus certificate, arranged
by exponent modulo eight. The plus and minus signs on the two parts of
q₁ let us apply the parallelogram law before bounding any tail.
-/
namespace Bolza.Radial
noncomputable section
set_option maxHeartbeats 3000000

def series (w : ℂ) : List ℝ → ℂ
  | [] => 0
  | a::p => (a:ℂ) + w*series w p
def major : List ℝ → ℝ
  | [] => 0
  | a::p => |a| + 0.001*major p

def tailA : List ℝ :=
  [1.2879424418425303350394253,5.8516813155809953659259957,
   8.2276061138384489155209239,-2.525372377508976843762924,11.64416528426600634263218]
def tailB : List ℝ :=
  [4.1935029532859083970292246,-3.3622770729782680047737643,
   -0.84129426195902199416503131,-10.962942440751068536526799]
def tailC : List ℝ :=
  [2.6835276369078405005930929,-5.0204125120206253005861887,
   -19.636344887329812344567148,16.952794273868760860464714]

def A (z : ℂ) := series (z^8) (0.094491118252306806803629134::tailA)
def B (z : ℂ) := series (z^8) ((-0.92298095918613920729218116)::tailB)
def C (z : ℂ) := series (z^8) (0.59063864742864263005160647::tailC)

def q₁ (z : ℂ) := A z + z^4 * B z
def q₂ (z : ℂ) := -Complex.I * (A z - z^4 * B z)
def q₃ (z : ℂ) := z^2 * C z

def density (z : ℂ) (n : ℝ) : ℝ :=
  (1-‖z‖^2)^4 * (‖q₁ z‖^2 + ‖q₂ z‖^2 + ‖q₃ z‖^2) / (48*n^2)

def profile (x a b c : ℝ) : ℝ := (1-x)^4 * (2*a^2 + 2*x^4*b^2 + x^2*c^2)

private theorem para (a b : ℂ) :
    ‖a+b‖^2 + ‖a-b‖^2 = 2*‖a‖^2 + 2*‖b‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.sub_re, Complex.add_im, Complex.sub_im]
  ring

theorem density_eq (z : ℂ) (n : ℝ) :
    density z n = profile (‖z‖^2) ‖A z‖ ‖B z‖ ‖C z‖ / (48*n^2) := by
  rw [density,q₁,q₂,q₃,Complex.norm_mul,norm_neg,Complex.norm_I,one_mul,para,
    Complex.norm_mul,Complex.norm_mul,Complex.norm_pow,Complex.norm_pow,profile]
  ring

theorem majorant (w : ℂ) (hw : ‖w‖ ≤ 0.001) (p : List ℝ) :
    ‖series w p‖ ≤ major p := by
  induction p with
  | nil => simp [series,major]
  | cons a p ih =>
    rw [series,major]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_mul]
    exact add_le_add le_rfl (mul_le_mul hw ih (norm_nonneg _) (by norm_num))

theorem piece {z : ℂ} (hz : ‖z‖^2 ≤ 0.17) {a l h : ℝ} {p : List ℝ}
    (lo : l ≤ |a|) (hi : |a| ≤ h) (coef : major p ≤ 5) :
    l-0.025*‖z‖^2 ≤ ‖series (z^8) (a::p)‖ ∧ ‖series (z^8) (a::p)‖ ≤ h+0.025*‖z‖^2 := by
  have w : ‖z^8‖ ≤ 0.001 := by
    rw [Complex.norm_pow,show 8 = 2*4 by decide,pow_mul]
    exact le_trans (pow_le_pow_left₀ (sq_nonneg _) hz 4) (by norm_num)
  have t : ‖z^8 * series (z^8) p‖ ≤ 0.025*‖z‖^2 := by
    rw [Complex.norm_mul]
    have m := (majorant _ w p).trans coef
    apply (mul_le_mul_of_nonneg_left m (norm_nonneg (z^8))).trans
    rw [Complex.norm_pow]
    have u := pow_le_pow_left₀ (sq_nonneg _) hz 3
    linarith only [sq_nonneg ‖z‖,mul_le_mul_of_nonneg_right u (sq_nonneg ‖z‖)]
  rw [series]
  have an : ‖(a:ℂ)‖ = |a| := by rw [Complex.norm_real, Real.norm_eq_abs]
  constructor
  · have v := norm_sub_le ((a:ℂ)+z^8*series (z^8) p) (z^8*series (z^8) p)
    rw [add_sub_cancel_right,an] at v
    linarith only [v,t,lo]
  · exact (norm_add_le _ _).trans (add_le_add (an.le.trans hi) t)

def lower (x : ℝ) := profile x (0.094491-0.025*x) (0.922980-0.025*x) (0.590638-0.025*x)
def upper (x : ℝ) := profile x (0.094492+0.025*x) (0.922981+0.025*x) (0.590639+0.025*x)

theorem compare {z : ℂ} (hz : ‖z‖^2 ≤ 0.17) :
    lower (‖z‖^2) ≤ profile (‖z‖^2) ‖A z‖ ‖B z‖ ‖C z‖ ∧
      profile (‖z‖^2) ‖A z‖ ‖B z‖ ‖C z‖ ≤ upper (‖z‖^2) := by
  have a : 0.094491-0.025*‖z‖^2 ≤ ‖A z‖ ∧ ‖A z‖ ≤ 0.094492+0.025*‖z‖^2 := by
    unfold A; apply piece hz <;> norm_num [tailA,major,abs_div]
  have b : 0.922980-0.025*‖z‖^2 ≤ ‖B z‖ ∧ ‖B z‖ ≤ 0.922981+0.025*‖z‖^2 := by
    unfold B; apply piece hz <;> norm_num [tailB,major,abs_div]
  have c : 0.590638-0.025*‖z‖^2 ≤ ‖C z‖ ∧ ‖C z‖ ≤ 0.590639+0.025*‖z‖^2 := by
    unfold C; apply piece hz <;> norm_num [tailC,major,abs_div]
  unfold lower upper profile
  constructor
  · gcongr <;> linarith only [hz,a.1,b.1,c.1]
  · gcongr <;> linarith only [a.2,b.2,c.2]

end
end Bolza.Radial
