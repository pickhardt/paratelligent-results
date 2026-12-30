import PeriodNormRoot
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The angular mean of the monic integrand inside the unit disk.
The fourth power in 1-x⁴ gives the Fourier modes 4n. We take their
products in the complex field and integrate on the ordinary circle. -/
namespace Bolza.PeriodNorm
open Real MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

def wave (t : ℝ) := Complex.exp (((4*t : ℝ):ℂ) * Complex.I)

theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem orthogonal (i j : ℕ) :
    (∫ t in (0:ℝ)..2*π, wave t ^ i * conj (wave t ^ j)) =
      if i=j then ((2*π:ℝ):ℂ) else 0 := by
  let k : ℤ := 4*((i:ℤ)-j)
  have turn (t : ℝ) :
      wave t ^ i * conj (wave t ^ j) = Complex.exp ((k*Complex.I)*t) := by
    unfold wave
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,map_natCast]
    unfold k
    push_cast
    ring_nf
  simp_rw [turn]
  split
  · rename_i h
    subst j
    simp [k,Complex.real_smul]
  · rename_i h
    have ne : k ≠ 0 := mul_ne_zero (by decide) (sub_ne_zero.mpr (by exact_mod_cast h))
    have endpt : Complex.exp ((k*Complex.I)*((2*π:ℝ):ℂ)) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2
      push_cast
      ring
    rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr ne) Complex.I_ne_zero),endpt]
    simp

def point (r t : ℝ) : ℂ := (r:ℂ)^4 * wave t
def pair (r : ℝ) (p : ℕ × ℕ) (t : ℝ) :=
  kernelTerm (point r t) p.1 * conj (kernelTerm (point r t) p.2)

theorem point_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖point r t‖ = r^4 := by
  rw [point,norm_mul,wave_norm,mul_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr]

theorem pair_mean (r : ℝ) (i j : ℕ) :
    (∫ t in (0:ℝ)..2*π, pair r (i,j) t) =
      if i=j then ((2*π * (v i*r^(8*i)):ℝ):ℂ) else 0 := by
  have pair_eq (t : ℝ) : pair r (i,j) t =
      ((a i:ℂ)*((r:ℂ)^4)^i * ((a j:ℂ)*((r:ℂ)^4)^j)) *
        (wave t ^ i * conj (wave t ^ j)) := by
    simp only [pair,kernelTerm,point,mul_pow,map_mul,map_pow,Complex.conj_ofReal]
    ring
  simp_rw [pair_eq]
  rw [intervalIntegral.integral_const_mul,orthogonal]
  split
  · rename_i h
    subst j
    have hv : v i = a i ^ 2 := rfl
    rw [hv,Nat.mul_comm 8 i, pow_mul]
    push_cast
    rw [← pow_mul,Nat.mul_comm 4 i,pow_mul]
    ring
  · exact mul_zero _

private theorem sum_pair (r t : ℝ) (h : ‖point r t‖ < 1) :
    HasSum (fun p => pair r p t) ((‖1 - point r t‖⁻¹:ℝ):ℂ) := by
  let f := kernelTerm (point r t)
  have hf : Summable fun n => ‖f n‖ := kernel_summable h
  have hg : Summable fun n => ‖conj (f n)‖ := by simpa using hf
  have hs := summable_mul_of_summable_norm hf hg
  have e := tsum_mul_tsum_of_summable_norm hf hg
  rw [← Complex.conj_tsum,Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm h] at e
  rw [e]
  exact hs.hasSum

theorem pair_integral {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    HasSum (fun p => ∫ t in (0:ℝ)..2*π, pair r p t)
      ((∫ t in (0:ℝ)..2*π, ‖1 - point r t‖⁻¹ : ℝ):ℂ) := by
  have h4 : r^4 < 1 := pow_lt_one₀ hr hu (by decide)
  have g := summable_geometric_of_lt_one (pow_nonneg hr 4) h4
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := pair r) (fun p _ => (r^4)^p.1 * (r^4)^p.2) ?_ ?_ ?_ ?_ ?_
  · intro p
    have part (n : ℕ) : Continuous (fun t => kernelTerm (point r t) n) := by
      unfold kernelTerm point wave
      fun_prop
    have c : Continuous (pair r p) := (part p.1).mul (part p.2).star
    exact c.aestronglyMeasurable
  · intro p
    apply ae_of_all
    intro t _
    rw [pair,norm_mul,Complex.norm_conj,← point_norm hr t]
    exact mul_le_mul (kernel_le _ _) (kernel_le _ _) (norm_nonneg _) (by positivity)
  · exact ae_of_all _ fun _ _ => g.mul_of_nonneg g (fun _ => by dsimp; positivity)
      (fun _ => by dsimp; positivity)
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun t _ => sum_pair _ t (by rw [point_norm hr]; exact h4)

/-- Angular integration leaves precisely the central-binomial squares. -/
theorem angular {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    (∫ t in (0:ℝ)..2*π, ‖1 - point r t‖⁻¹) =
       2*π * ∑' i, v i * r^(8*i) := by
  have h := pair_integral hr hu
  apply Complex.ofReal_injective
  rw [← h.tsum_eq,h.summable.tsum_prod,← tsum_mul_left,Complex.ofReal_tsum]
  apply tsum_congr
  intro i
  rw [tsum_eq_single i]
  · rw [pair_mean,if_pos rfl]
  · intro j hj
    rw [pair_mean, if_neg (Ne.symm hj)]

#print axioms orthogonal
#print axioms angular
end
end Bolza.PeriodNorm
