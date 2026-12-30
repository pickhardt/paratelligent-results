import GaussAnalytic
import GaussMoments

/-! # Certified product rule with rational data

The one-dimensional error consists of a uniform Taylor remainder counted
twice, plus the 160 weighted moment residuals. Positivity and total mass
one preserve a uniform error. A second application bounds the tensor rule.
The variables only require separate holomorphic extensions. -/
namespace Bolza.Gauss
open Set MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 2500000

private def mean (f : ℝ → ℝ) := ∫ x in Icc (0:ℝ) 1, f x
private def sample (f : ℝ → ℝ) := ∑ i, weight i * f (node i)

private theorem closeMean {f g : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ C) :
    |mean f - mean g| ≤ C := by
  unfold mean
  rw [← integral_sub hf.integrableOn_Icc hg.integrableOn_Icc]
  have a := norm_setIntegral_le_of_norm_le_const (μ:=volume)
    (s:=Icc (0:ℝ) 1) (f:=fun x => f x - g x) (measure_Icc_lt_top)
    (C:=C) (fun x hx => by rw [Real.norm_eq_abs]; exact h x hx)
  simpa [Real.norm_eq_abs,Real.volume_real_Icc] using a

private theorem closeSample {f g : ℝ → ℝ} {C : ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ C) :
    |sample f - sample g| ≤ C := by
  unfold sample
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, weight i*C := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (nonneg i)]
      exact mul_le_mul_of_nonneg_left (h _ (inside i)) (nonneg i)
    _ = _ := by rw [← sum_mul,total,one_mul]

private theorem compareSeries {ι : Type} (s : Finset ι)
    (c : ι → ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Icc (0:ℝ) 1))
    (C : ℝ) (h : ∀ i ∈ s, |c i| * |mean (f i) - sample (f i)| ≤ C) :
    |mean (fun x => ∑ i ∈ s, c i * f i x) - sample (fun x => ∑ i ∈ s, c i * f i x)| ≤
      s.card*C := by
  have e : mean (fun x => ∑ i ∈ s, c i*f i x) = ∑ i ∈ s, c i*mean (f i) := by
    unfold mean
    rw [integral_finset_sum s (f:=fun i x => c i*f i x) (fun i hi =>
      ((hf i hi).integrableOn_Icc).const_mul _)]
    simp only [integral_const_mul]
  have d : sample (fun x => ∑ i ∈ s, c i*f i x) = ∑ i ∈ s, c i*sample (f i) := by
    simp only [sample,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e,d,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ s, C := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub, abs_mul]
      exact h i hi
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem sliceError {f : ℝ → ℝ} (a : AnalyticSlice f) :
    |mean f - sample f| ≤ 4/10^12 := by
  obtain ⟨c,hc,tail⟩ := a.polynomial
  let p := fun x : ℝ => ∑ k ∈ range 160, c k*(x-1/2)^k
  have cont : ContinuousOn p (Icc 0 1) := by
    unfold p; fun_prop
  have l : |mean f - mean p| ≤ 1/10^16 := closeMean a.cont cont tail
  have r : |sample f - sample p| ≤ 1/10^16 := closeSample tail
  have b := compareSeries (range 160) c (fun k x => (x-1/2)^k)
    (fun _ _ => by fun_prop) (10^32*(1/10^46))
    (fun k hk => mul_le_mul (hc _ (mem_range.mp hk)) (moment k (mem_range.mp hk))
      (abs_nonneg _) (by positivity))
  rw [card_range] at b
  change |mean p - sample p| ≤ _ at b
  norm_num at b
  rw [abs_le] at b l r ⊢
  constructor <;> linarith

private theorem meanCont {f : ℝ → ℝ → ℝ} (a : AnalyticSquare f) :
    ContinuousOn (fun x => mean (f x)) (Icc 0 1) := by
  apply continuousOn_of_dominated (F:=f) (μ:=volume.restrict (Icc (0:ℝ) 1))
    (bound:=fun _ => 10^24)
  · exact fun x hx => (a.2 _ hx).cont.integrableOn_Icc.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (a.2 _ hx).norm hy
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (a.1 _ hy).cont

theorem error {f : ℝ → ℝ → ℝ} (a : AnalyticSquare f) :
    |(∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1, f x y) -
      ∑ i : Fin 80, weight i * ∑ j : Fin 80, weight j * f (node i) (node j)| ≤ 1/10^11 := by
  have cs : ContinuousOn (fun x => sample (f x)) (Icc 0 1) := by
    apply continuousOn_finset_sum
    intro j _
    exact continuousOn_const.mul (a.1 _ (inside j)).cont
  have b := closeMean (meanCont a) cs (C:=4/10^12) (fun x hx => sliceError (a.2 x hx))
  have c := closeSample (f:=fun y => mean (fun x => f x y))
    (g:=fun y => sample (fun x => f x y)) (C:=4/10^12)
    (fun y hy => sliceError (a.1 _ hy))
  have eq : mean (fun x => sample (f x)) = sample (fun y => mean (fun x => f x y)) := by
    unfold mean sample
    rw [integral_finset_sum univ (f:=fun j x => weight j*f x (node j)) (fun j _ =>
      ((a.1 _ (inside j)).cont.integrableOn_Icc).const_mul _)]
    simp only [integral_const_mul]
  have eq' : sample (fun y => sample (fun x => f x y)) = sample (fun x => sample (f x)) := by
    simp only [sample,mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  change |mean (fun x => mean (f x)) - sample (fun x => sample (f x))| ≤ 1/10^11
  rw [eq] at b
  rw [eq'] at c
  rw [abs_le] at b c ⊢
  constructor <;> linarith
#print axioms error
end
end Bolza.Gauss
