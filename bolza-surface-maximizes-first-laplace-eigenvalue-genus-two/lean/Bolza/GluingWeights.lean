import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pointwise quotient and product estimates. The weight of the nearest
tile is one before normalization. The formulas use the positive
Laplacian. The sign of the mixed term is irrelevant to the norm. -/
namespace Bolza.Gluing
noncomputable section
set_option maxHeartbeats 1400000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def adj (i w : ℝ) (a b : V) := i • (a - w • (i • (a+b)))

private theorem bound_adj (i w : ℝ) (hi : 0 ≤ i) (hw : 0 ≤ w) (a b : V) :
    ‖adj i w a b‖ ≤ i*(‖a‖ + w*(i*(‖a‖+‖b‖))) := by
  unfold adj
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hi]
  apply mul_le_mul_of_nonneg_left _ hi
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg hi]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) hi) hw

theorem quotient {i q r M : ℝ} (hi : 0 ≤ i) (hq : 0 ≤ q) (hr : 0 ≤ r)
    {a b : V} (h : ‖a‖ + ‖b‖ ≤ M) :
    ‖adj i q a b‖ + ‖adj i r b a‖ ≤ (1+(q+r)*i)*(M*i) := by
  refine (add_le_add (bound_adj i q hi hq a b) (bound_adj i r hi hr b a)).trans ?_
  calc
    _ = (1+(q+r)*i)*((‖a‖+‖b‖)*i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hi) (by positivity)

/-- Local first and second derivatives of the two unnormalized
weights in an orthonormal tangent frame. -/
structure Jet where
  u : ℂ
  v : ℂ
  l : ℝ
  m : ℝ

open scoped ComplexConjugate
def dot (a b : ℂ) := (a * conj b).re

private theorem dot_le (a b : ℂ) : |dot a b| ≤ ‖a‖*‖b‖ := by
  unfold dot
  exact (Complex.abs_re_le_norm _).trans (by rw [Complex.norm_mul,Complex.norm_conj])

namespace Jet
variable (j : Jet)
def g (i : ℝ) := i • (j.u+j.v)
def left (i q : ℝ) := adj i q j.u j.v
def right (i r : ℝ) := adj i r j.v j.u
def lapL (i q : ℝ) := adj i q j.l j.m + 2 * dot (j.left i q) (j.g i)
def lapR (i r : ℝ) := adj i r j.m j.l + 2 * dot (j.right i r) (j.g i)

theorem costs {i q r G L : ℝ} (hi : 0 ≤ i) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hg : ‖j.u‖ + ‖j.v‖ ≤ G) (hl : |j.l| + |j.m| ≤ L) :
    ‖j.left i q‖ + ‖j.right i r‖ ≤ (1+(q+r)*i)*(G*i) ∧
    |j.lapL i q| + |j.lapR i r| ≤ (1+(q+r)*i)*(L*i + 2*(G*i)^2) := by
  have e : ‖j.left i q‖ + ‖j.right i r‖ ≤ (1+(q+r)*i)*(G*i) :=
    quotient hi hq hr hg
  have f : ‖j.g i‖ ≤ G*i := by
    rw [g,norm_smul,Real.norm_eq_abs,abs_of_nonneg hi,mul_comm G i]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans hg) hi
  have a := quotient (a:=j.l) (b:=j.m) (M:=L) hi hq hr (by simpa using hl)
  simp only [Real.norm_eq_abs] at a
  have b := mul_le_mul e f (norm_nonneg _) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans e)
  have c (z : ℂ) : |2 * dot z (j.g i)| ≤ 2 * (‖z‖*‖j.g i‖) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (dot_le _ _) (by norm_num)
  refine ⟨e,?_⟩
  unfold lapL lapR
  refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
  linarith only [a,b,c (j.left i q),c (j.right i r)]
end Jet

private theorem real_smul_bound {a m : ℝ} {v : V} (ha : 0 ≤ a) (hv : ‖v‖ ≤ m) :
    ‖a • v‖ ≤ a*m := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hv ha

theorem shift {q r D : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r)
    {u v : V} (hu : ‖u‖ ≤ |D|) (hv : ‖v‖ ≤ |D|) :
    ‖(1+(q+r))⁻¹ • (q • u + r • v)‖ ≤ |D| := by
  refine (real_smul_bound (by positivity : 0 ≤ (1+(q+r))⁻¹)
    ((norm_add_le _ _).trans (add_le_add (real_smul_bound hq hu)
      (real_smul_bound hr hv)))).trans ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [abs_nonneg D]

theorem weighted {i q r P Q R : ℝ} (hi : 0 ≤ i) (hq : 0 ≤ q) (hr : 0 ≤ r)
    {a b c : V} (ha : ‖a‖ ≤ P) (hb : ‖b‖ ≤ Q) (hc : ‖c‖ ≤ R) :
    ‖i • (a + q • b + r • c)‖ ≤ (P + q*Q + r*R)*i := by
  rw [mul_comm _ i]
  exact real_smul_bound hi ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ha (real_smul_bound hq hb)))
    (real_smul_bound hr hc)))

theorem deviation {x a b u v : V} {P l m D G L H : ℝ}
    (hx : ‖x‖ ≤ P) (ha : ‖a‖ ≤ |D|) (hb : ‖b‖ ≤ |D|)
    (hL : |l|+|m| ≤ L) (hH : ‖u‖+‖v‖ ≤ H*|G|) :
    ‖x + (l • a + m • b) - (2:ℝ) • (u+v)‖ ≤ P + L*|D| + 2*H*|G| := by
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hx ((norm_add_le _ _).trans ?_))) ?_)
  · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hL (abs_nonneg _))
  · rw [mul_assoc]
    exact real_smul_bound (by norm_num) ((norm_add_le _ _).trans hH)
#print axioms Jet.costs
#print axioms shift
#print axioms deviation
end
end Bolza.Gluing
