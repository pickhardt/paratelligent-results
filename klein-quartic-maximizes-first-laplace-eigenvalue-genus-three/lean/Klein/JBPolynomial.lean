import JBJet
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! # The finite column on the disk

The two amplitudes multiplying each reflected pair are equal, including
the zero-frequency term. The norm estimates below use exactly the same
eight vectors, 79 amplitudes and radial coefficients as the edge
calculation. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open Column
open scoped ComplexConjugate

abbrev Vec := EuclideanSpace ℂ (Fin 8)

def mode (b : Bool) (i : ℕ) : Vec := (WithLp.equiv 2 _).symm (fun k : Fin 8 => Trial.vector b k.val i)

theorem mode_bound (b : Bool) (i : ℕ) : ‖mode b i‖ ≤ 3 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2]
  have q : ∑ k : Fin 8, ‖mode b i k‖^2 ≤ ∑ _k : Fin 8, (1:ℝ)^2 :=
    sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (Trial.vector_norm b k.val i) _
  exact q.trans (by norm_num)

def combine (i : ℕ) (u v : ℂ) : Vec :=
  exactAmplitude i • (u • mode false i + v • mode true i)

theorem combine_bound (i : ℕ) {u v : ℂ} {R : ℝ} (p : ‖u‖ ≤ R) (q : ‖v‖ ≤ R) :
    ‖combine i u v‖ ≤ 6*magnitude i*R := by
  rw [combine,norm_smul,amplitude_norm]
  have h : 0 ≤ magnitude i := sqrt_nonneg _
  rw [show 6*magnitude i*R = magnitude i*(R*3+R*3) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) h
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul p (mode_bound _ _) (norm_nonneg _) ((norm_nonneg _).trans p))
    (mul_le_mul q (mode_bound _ _) (norm_nonneg _) ((norm_nonneg _).trans q))

def poly (z : ℂ) (F : Jet → ℂ) : Vec :=
  ∑ i ∈ range 79, ∑ j ∈ range 51, (coeff (freq i) j:ℂ) •
    combine i (F (Jet.mon z (freq i+j) j)) (F (Jet.mon z j (freq i+j)))

def boundTerm (d n : ℕ) := (n:ℝ)^d * (0.301:ℝ)^n / (0.301:ℝ)^d

theorem budget {z : ℂ} (p : ‖z‖ ≤ 0.301) {d : ℕ} {F : Jet → ℂ}
    (h : ∀ n f, Jet.bound n f → ‖F f‖ ≤ boundTerm d n) :
    ‖poly z F‖ ≤ normBudget d := by
  unfold poly normBudget
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  refine (norm_sum_le _ _).trans (sum_le_sum (fun j _ => ?_))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have x := h _ _ (Jet.mon_bound p (freq i+j) j)
  have y := h _ _ (Jet.mon_bound p j (freq i+j))
  rw [show freq i+j+j=degree i j by unfold degree; omega] at x
  rw [show j+(freq i+j)=degree i j by unfold degree; omega] at y
  refine (mul_le_mul_of_nonneg_left (combine_bound i x y) (abs_nonneg _)).trans_eq ?_
  unfold rate boundTerm
  ring

def F (z : ℂ) := poly z Jet.value
def partialD (z : ℂ) (i : Bool) := poly z (fun f => f.first i)
def partialDD (z : ℂ) (i j : Bool) := poly z (fun f => f.second i j)

theorem first_bound {z : ℂ} (p : ‖z‖ ≤ 0.301) (i : Bool) :
    ‖partialD z i‖ ≤ normBudget 1 := by
  apply budget p
  exact fun _ _ h => by simpa only [boundTerm,pow_one] using h.2.1 i

theorem second_bound {z : ℂ} (p : ‖z‖ ≤ 0.301) (i j : Bool) :
    ‖partialDD z i j‖ ≤ normBudget 2 :=
  budget p (fun _ _ h => h.2.2 i j)

def remainder (z : ℂ) : Vec :=
  ∑ i ∈ range 79,
    (residual (freq i) 50 (‖z‖^2):ℂ) • combine i (z^freq i) (conj z^freq i)

theorem residual_bound (z : ℂ) : ‖remainder z‖ ≤ residualBound ‖z‖ := by
  unfold remainder residualBound
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_comm _ |residual _ _ _|]
  exact mul_le_mul_of_nonneg_left (combine_bound i (by rw [norm_pow])
    (by rw [norm_pow,Complex.norm_conj])) (abs_nonneg _)

#print axioms first_bound
#print axioms residual_bound
end Tiles
end
end Klein.Stability
