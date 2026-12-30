import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The complex Gram matrix of a weight triple

The rotation relates the first two diagonal entries and rules out their
couplings to the third column. Reflection across the circular side then
determines the last diagonal entry and the remaining off-diagonal pair.
This argument applies equally to the raw and projected coefficients. -/
namespace Bolza.Quasi.Weight
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def axes (i : Fin 3) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if i = 0 then ![v 0,-v 1,v 2] else
  if i = 1 then ![v 1,-v 0,-v 2] else
  ![v 2,-v 1,v 0]

def move (i : Fin 3) (v : Fin 3 → ℂ) (j : Fin 3) :=
  if i = 1 then axes i v j else star (axes i v j)

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {g : Fin 3 → X ≃ᵐ X} {w : Fin 3 → X → ℂ}

def Law (μ : Measure X) (g : Fin 3 → X ≃ᵐ X) (w : Fin 3 → X → ℂ) : Prop :=
  ∀ i, ∀ᵐ x ∂μ, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ j, w j (g i x) = a * move i (fun k => w k x) j

private theorem energy_move (i : Fin 3) (v : Fin 3 → ℂ) :
    (∑ j, ‖move i v j‖^2) = ∑ j, ‖v j‖^2 := by
  fin_cases i <;> simp [move,axes,Fin.sum_univ_three] <;> ring

theorem Law.energy (h : Law μ g w) (i : Fin 3) :
    ∀ᵐ x ∂μ, (∑ j, ‖w j (g i x)‖^2) = ∑ j, ‖w j x‖^2 := by
  filter_upwards [h i] with x hx
  obtain ⟨a,ha,e⟩ := hx
  simp only [e,norm_mul,ha,one_mul]
  exact energy_move i (fun k => w k x)

private theorem cancel_phase {a : ℂ} (ha : ‖a‖ = 1) (u v : ℂ) :
    star (a*u) * (a*v) = star u * v := by
  have e : star a * a = 1 := by rw [Complex.star_def,Complex.conj_mul',ha]; norm_num
  rw [star_mul',mul_mul_mul_comm,e,one_mul]

def pairing (μ : Measure X) (w : Fin 3 → X → ℂ) (i j : Fin 3) :=
  ∫ x, star (w i x) * w j x ∂μ

theorem diag (μ : Measure X) (w : Fin 3 → X → ℂ) (i : Fin 3) :
    pairing μ w i i = ((∫ x, ‖w i x‖^2 ∂μ : ℝ) : ℂ) := by
  rw [pairing,← integral_complex_ofReal]
  simp only [Complex.star_def,Complex.conj_mul',Complex.ofReal_pow]

private theorem reverse (μ : Measure X) (w : Fin 3 → X → ℂ) (i j : Fin 3) :
    pairing μ w i j = star (pairing μ w j i) := by
  unfold pairing
  rw [Complex.star_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change star (w i x) * w j x = star (star (w j x) * w i x)
  rw [star_mul',star_star,mul_comm]

variable (mp : ∀ i, MeasurePreserving (g i) μ μ)

include mp in
private theorem pull (h : Law μ g w) (i j k : Fin 3) :
    pairing μ w j k =
      ∫ x, star (move i (fun l => w l x) j) * move i (fun l => w l x) k ∂μ := by
  rw [pairing,← (mp i).integral_comp' (fun x => star (w j x) * w k x)]
  apply integral_congr_ae
  filter_upwards [h i] with x hx
  obtain ⟨a,ha,e⟩ := hx
  rw [e j,e k,cancel_phase ha]

include mp in
theorem Law.uniform (h : Law μ g w) (i : Fin 3) :
    (∑ j, ∫ x, ‖w j x‖^2 ∂μ) = 3 * ∫ x, ‖w i x‖^2 ∂μ := by
  have eq (j k : Fin 3) (e : ∀ v, ‖move k v 0‖ = ‖v j‖) :
      (∫ x, ‖w 0 x‖^2 ∂μ) = ∫ x, ‖w j x‖^2 ∂μ := by
    rw [← (mp k).integral_comp' (fun x => ‖w 0 x‖^2)]
    apply integral_congr_ae
    filter_upwards [h k] with x hx
    obtain ⟨a,ha,t⟩ := hx
    rw [t 0,norm_mul,ha,one_mul,e]
  have one := eq 1 1 (fun _ => rfl)
  have two := eq 2 2 (fun v => norm_star (v 2))
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp only [Fin.reduceFinMk] <;> linarith only [one,two]

include mp in
theorem Law.cross (h : Law μ g w) (i j : Fin 3) (ne : i ≠ j) :
    pairing μ w i j = 0 := by
  have a : pairing μ w 0 2 = -pairing μ w 1 2 := by
    rw [pull mp h 1 0 2]
    change (∫ x, star (w 1 x) * -w 2 x ∂μ) = _
    simp only [pairing,mul_neg,integral_neg]
  have b : pairing μ w 1 2 = pairing μ w 0 2 := by
    rw [pull mp h 1 1 2]
    change (∫ x, star (-w 0 x) * -w 2 x ∂μ) = _
    simp only [pairing,star_neg,neg_mul_neg]
  have c : pairing μ w 0 2 = 0 := by
    have t : (2:ℂ) * pairing μ w 0 2 = 0 := by
      rw [two_mul, ← b]
      have t' : pairing μ w 1 2 = -pairing μ w 1 2 := b.trans a
      exact (congrArg (fun z => z + pairing μ w 1 2) t').trans (neg_add_cancel _)
    exact (mul_eq_zero.mp t).resolve_left (by norm_num)
  have d : pairing μ w 1 2 = 0 := b.trans c
  have e : pairing μ w 0 1 = 0 := by
    rw [pull mp h 2 0 1]
    change (∫ x, star (star (w 2 x)) * star (-w 1 x) ∂μ) = _
    simp only [star_star,star_neg,mul_neg,integral_neg,neg_mul,mul_comm (w 2 _)]
    exact (congrArg Neg.neg d).trans neg_zero
  have f : pairing μ w 1 0 = 0 := by rw [reverse μ w 1 0,e,star_zero]
  have g' : pairing μ w 2 0 = 0 := by rw [reverse μ w 2 0,c,star_zero]
  have h' : pairing μ w 2 1 = 0 := by rw [reverse μ w 2 1,d,star_zero]
  fin_cases i <;> fin_cases j <;> first | exact c | exact d | exact e | exact f | exact g' | exact h' | exact (ne rfl).elim

#print axioms Law.energy
#print axioms Law.uniform
#print axioms Law.cross
end
end Bolza.Quasi.Weight
