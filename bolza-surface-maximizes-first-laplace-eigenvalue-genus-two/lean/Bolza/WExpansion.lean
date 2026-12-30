import WExpansionBase
import EighteenBeltrami
import EighteenCorrectionPoint

/-! # Integrating the first-order compression

The metric variation uses the ordinary gradient and conjugates the
Beltrami coefficient. Taking the real part after conjugating the entire
product puts it in the starred-gradient convention for moments. -/
namespace Bolza.Deformation.Expansion
open MeasureTheory Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 18000

private theorem component (a b c : ℂ) (u v w t : ℝ) :
    -2 * ((((w:ℂ) - (v:ℂ)*Complex.I) * a) * (u • b) * (t • c)).re =
      v*u*t * variation (-Complex.I * a) b c + w*u*t * variation a b c := by
  have e : (((w:ℂ) - (v:ℂ)*Complex.I) * a) * (u • b) * (t • c) =
      ((v*u*t:ℝ):ℂ) * ((-Complex.I*a)*b*c) + ((w*u*t:ℝ):ℂ) * (a*b*c) := by
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  rw [e,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,variation,variation]
  ring

theorem pointwise (g r : Fin 3 → ℂ) (u v w : First.V) :
    Correct.V (combine v w r) (∑ j, u j • star (g j)) (∑ k, u k • star (g k)) =
      ∑ i, ∑ j, ∑ k, (v i*u j*u k * variation (-Complex.I * r i) (g j) (g k) +
        w i*u j*u k * variation (r i) (g j) (g k)) := by
  have e : (∑ j, u j • star (g j)) = star (∑ j, u j • g j) := by
    simp only [star_sum,star_smul,star_trivial]
  rw [e,Correct.V,← Complex.star_def,← star_mul',← star_mul',Complex.star_def,
    Complex.conj_re,combine,Finset.sum_mul,Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum _ _ (((w i:ℂ) - (v i:ℂ)*Complex.I) * r i),Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => component _ _ _ _ _ _ _)

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : Fin 3 → Lp ℂ 2 μ) (r : Fin 3 → Lp ℂ ⊤ μ) (u v w : First.V)

private theorem finite_sum {f : Fin 3 → X → ℝ} {c : Fin 3 → ℝ}
    (h : ∀ i, Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = c i) :
    Integrable (fun x => ∑ i, f i x) μ ∧ (∫ x, ∑ i, f i x ∂μ) = ∑ i, c i := by
  exact ⟨integrable_finset_sum _ fun i _ => (h i).1,
    (integral_finset_sum _ fun i _ => (h i).1).trans (Finset.sum_congr rfl fun i _ => (h i).2)⟩

private theorem single (i j k : Fin 3) (s t : ℝ) :
    Integrable (fun x => s * entry g r true i j k x + t * entry g r false i j k x) μ ∧
    (∫ x, s * entry g r true i j k x + t * entry g r false i j k x ∂μ) =
      s * M g r true i j k + t * M g r false i j k := by
  have a := (entry_integrable g r true i j k).const_mul s
  have b := (entry_integrable g r false i j k).const_mul t
  refine ⟨a.add b,?_⟩
  rw [integral_add a b,integral_const_mul,integral_const_mul]
  rfl

theorem integral :
    Integrable (fun x => Correct.V (combine v w (fun i => r i x))
      (∑ j, u j • star (g j x)) (∑ k, u k • star (g k x))) μ ∧
    (∫ x, Correct.V (combine v w (fun i => r i x))
      (∑ j, u j • star (g j x)) (∑ k, u k • star (g k x)) ∂μ) =
      ∑ i, ∑ j, ∑ k, (v i*u j*u k * M g r true i j k + w i*u j*u k * M g r false i j k) := by
  have e (x : X) := pointwise (fun j => g j x) (fun i => r i x) u v w
  simp_rw [e]
  exact finite_sum (fun i => finite_sum (fun j => finite_sum (fun k =>
    single g r i j k (v i*u j*u k) (w i*u j*u k))))

#print axioms pointwise
#print axioms integral
end
end Bolza.Deformation.Expansion
