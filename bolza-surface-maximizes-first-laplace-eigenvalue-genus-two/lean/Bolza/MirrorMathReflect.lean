import MirrorComputeField
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Star.BigOperators

/-! Conjugation carries the lower half of the lens to the upper half.
Each channel gains one real sign. This sign commutes with the rotation
matrix, so the bounds survive the reflection. -/
namespace Bolza.Mirror
open Finset
noncomputable section
set_option maxHeartbeats 2500000

def mobius (w : ℂ) := ((p:ℂ)+w)/(1+(p:ℂ)*w)

def error (i : ℕ) (w : ℂ) :=
  channel i (mobius w) - rotated (fun q => channel q (mobius (-star w))) i

private def parity : Option ℕ → ℂ
  | none => 1
  | some _ => -1

private def sign (i : ℕ) : ℂ := parity (input i).2.1

theorem real_star (x : ℝ) : star (x:ℂ) = (x:ℂ) := Complex.conj_ofReal x
theorem imag_star : star Complex.I = -Complex.I := Complex.conj_I

private theorem phase_star (r : Option ℕ) (m : ℕ) :
    phase r m = parity r * star (phase r m) := by
  cases r with
  | none => simp [phase,parity]
  | some m' => by_cases t : m%8 = m' <;> simp [phase,parity,t,imag_star]

private theorem mode_star_aux (lam : ℤ) (r : Option ℕ) (n : ℕ) (w : ℂ)
    (L : List (ℕ × ℤ)) :
    (L.map (blockValue lam r n (star w))).sum =
    parity r * star ((L.map (blockValue lam r n w)).sum) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,ih,star_add,mul_add]
    congr 1
    simp only [blockValue,star_mul',star_pow,real_star]
    conv_lhs => rw [phase_star r a.1]
    ring

private theorem channel_star (i : ℕ) (w : ℂ) :
    channel i (star w) = sign i * channel i w := by
  have e : complexPart i (star w) = sign i * star (complexPart i w) := by
    rw [complexPart,complexPart,star_sum,mul_sum]
    apply sum_congr rfl
    intro n _
    have u : mode i n (star w) = sign i * star (mode i n w) :=
      mode_star_aux (input i).1 (input i).2.1 n w (input i).2.2
    rw [u,star_pow,star_star,star_mul',star_star,mul_assoc]
  have t : star (sign i) = sign i := by
    unfold sign
    cases (input i).2.1 <;> simp [parity]
  rw [channel,e,star_mul',t,star_star,channel]
  ring

private theorem rotation_sign (i : ℕ) (hi : i < 9) (f : ℕ → ℂ) :
    rotated (fun q => sign q * f q) i = sign i * rotated f i := by
  have e (q : ℕ) (r : Option ℕ) (h : (input q).2.1 = r) : sign q = parity r := congrArg parity h
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [rotated,e 0 none rfl,e 1 (some 2) rfl,e 2 none rfl,e 3 none rfl,
      e 4 (some 1) rfl,e 5 none rfl,e 6 (some 3) rfl,e 7 none rfl,e 8 none rfl,parity] <;> ring

private theorem error_star (i : ℕ) (hi : i < 9) (w : ℂ) : error i (star w) = sign i * error i w := by
  have h (v : ℂ) : mobius (star v) = star (mobius v) := by
    simp only [mobius,star_div₀,star_add,star_one,real_star,star_mul']
  have e (q : ℕ) : channel q (mobius (-star (star w))) =
      sign q * channel q (mobius (-star w)) := by
    rw [← star_neg,h,channel_star]
  simp only [error,h w,e,channel_star,rotation_sign i hi,mul_sub]

def ErrorBounds (start len a b : ℕ) (w : ℂ) : Prop :=
  (∑ q ∈ range len, ‖error (start+q) w‖) ≤ (a:ℝ)/10^12 ∧
  ∀ u : ℕ → ℂ, (∀ q < len, ‖u q‖ ≤ 1) →
    (∀ q < len, DifferentiableAt ℝ
      (fun s : ℝ => error (start+q) (w+(s:ℂ)*u q)) 0) ∧
    (∑ q ∈ range len, ‖deriv (fun s : ℝ => error (start+q) (w+(s:ℂ)*u q)) 0‖)
      ≤ (b:ℝ)/10^12

variable {start len a b : ℕ} {w : ℂ}

theorem ErrorBounds.reflect (h : ErrorBounds start len a b (star w)) (hl : start+len ≤ 9) :
    ErrorBounds start len a b w := by
  have norm_sign (i : ℕ) : ‖sign i‖ = 1 := by
    unfold sign
    cases (input i).2.1 <;> simp [parity]
  constructor
  · refine le_trans (le_of_eq ?_) h.1
    apply sum_congr rfl
    intro q hq
    have := mem_range.mp hq
    rw [error_star _ (by omega),norm_mul,norm_sign,one_mul]
  intro u hu
  obtain ⟨f,d⟩ := h.2 (fun q => star (u q)) (fun q hq => by simpa using hu q hq)
  have eq (q : ℕ) (hq : q < len) (s : ℝ) : error (start+q) (w+(s:ℂ)*u q) =
      sign (start+q) * error (start+q) (star w+(s:ℂ)*star (u q)) := by
    have v := error_star (start+q) (by omega) (star w+(s:ℂ)*star (u q))
    simpa only [star_add,star_mul',real_star,star_star] using v
  have e (q : ℕ) (hq : q < len) : HasDerivAt
      (fun s : ℝ => error (start+q) (w+(s:ℂ)*u q))
      (sign (start+q) * deriv (fun s : ℝ => error (start+q) (star w+(s:ℂ)*star (u q))) 0) 0 := by
    simp_rw [eq q hq]
    exact (f q hq).hasDerivAt.const_mul _
  refine ⟨fun q hq => (e q hq).differentiableAt,le_trans (le_of_eq ?_) d⟩
  apply sum_congr rfl
  intro q hq
  rw [(e q (mem_range.mp hq)).deriv,norm_mul,norm_sign,one_mul]


#print axioms ErrorBounds.reflect
end
end Bolza.Mirror
