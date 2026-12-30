import ColumnRows
import ColumnPolynomial
import ColumnIntegral
import KAnalyticField
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The degree-119 calculation and the analytic expansion agree under
addition and multiplication. Uniqueness of the power series at zero
identifies the convolution with the Cauchy integral coefficients. -/
namespace Klein.Column
open Finset Metric Filter
open scoped NNReal Topology
noncomputable section
set_option maxHeartbeats 1700000
variable {F G : ℂ → ℂ} {M N : ℝ}

private theorem local_expansion (a : EdgeAnalytic F M) :
    ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => diskCoeff F n * z^n) (F z) := by
  have r := a.diff.hasFPowerSeriesOnBall (R := (3:ℝ≥0)) (by norm_num)
  filter_upwards [hasFPowerSeriesAt_iff.mp r.hasFPowerSeriesAt] with z hz
  rw [zero_add] at hz
  refine hz.congr_fun fun n => ?_
  rw [smul_eq_mul,mul_comm]
  rfl

private theorem unique_disk (a : EdgeAnalytic F M) (c : ℕ → ℂ)
    (h : ∀ᶠ z : ℂ in 𝓝 0, HasSum (fun n => c n * z^n) (F z)) :
    ∀ n, diskCoeff F n = c n := by
  have r := a.diff.hasFPowerSeriesOnBall (R := (3:ℝ≥0)) (by norm_num)
  have p : HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [h] with z hz
    rw [zero_add]
    refine hz.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm]
  have e := r.hasFPowerSeriesAt.eq_formalMultilinearSeries p
  intro n
  change (cauchyPowerSeries F 0 ((3:ℝ≥0):ℝ)).coeff n = _
  rw [e,FormalMultilinearSeries.coeff_ofScalars]

private theorem abs_series (a : EdgeAnalytic F M) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun k => ‖diskCoeff F k * z^k‖ := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one (r:=(1/3:ℝ)) (by norm_num) (by norm_num)).mul_left M)
  intro k
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans
    (a.coeffBound k)

theorem disk_add (a : EdgeAnalytic F M) (b : EdgeAnalytic G N) :
    ∀ n, diskCoeff (fun z => F z + G z) n = diskCoeff F n + diskCoeff G n := by
  refine unique_disk (a.plus b) (fun n => diskCoeff F n + diskCoeff G n) ?_
  filter_upwards [local_expansion a,local_expansion b] with z h k
  simpa only [add_mul] using h.add k

theorem disk_mul (a : EdgeAnalytic F M) (b : EdgeAnalytic G N) :
    ∀ n, diskCoeff (fun z => F z * G z) n =
      ∑ i ∈ range (n+1), diskCoeff F i * diskCoeff G (n-i) := by
  refine unique_disk (a.times b)
    (fun n => ∑ i ∈ range (n+1), diskCoeff F i * diskCoeff G (n-i)) ?_
  filter_upwards [local_expansion a,local_expansion b,ball_mem_nhds (0:ℂ)
    (show (0:ℝ)<1 by norm_num)] with z h k hz
  rw [mem_ball,dist_zero_right] at hz
  have u := abs_series a hz.le
  have v := abs_series b hz.le
  have w := summable_norm_sum_mul_range_of_summable_norm u v
  rw [← h.tsum_eq,← k.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm u v]
  refine w.of_norm.hasSum.congr_fun fun n => ?_
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_mul_mul_comm (diskCoeff F i) (z^i),← pow_add,
    Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.mp hi))]

variable {p : ℕ → ℂ} {h : ParamOk p} {x y : P}
def Represents (h : ParamOk p) (x : P) (F : ℂ → ℂ) (M : ℝ) :=
  EdgeAnalytic F M ∧ ∀ i < depth, row h x i = diskCoeff F i

theorem Represents.add (a : Represents h x F M) (b : Represents h y G N) :
    Represents h (addP x y) (fun z => F z + G z) (M+N) := by
  refine ⟨a.1.plus b.1, fun i hi => ?_⟩
  rw [row_add,disk_add a.1 b.1,a.2 i hi,b.2 i hi]

theorem Represents.mul (a : Represents h x F M) (b : Represents h y G N) :
    Represents h (mulP x y) (fun z => F z * G z) (M*N) := by
  refine ⟨a.1.times b.1, fun n hn => ?_⟩
  rw [row_mul h x y n hn,disk_mul a.1 b.1]
  apply sum_congr rfl
  intro i hi
  have m := mem_range.mp hi
  rw [a.2 i (by omega), b.2 (n-i) (by omega)]

theorem Represents.error (a : Represents h x F M) (hM : M ≤ 10^21) :
    ‖edgeMean F - exactValue h (integral x)‖ ≤ 1 / 10^36 :=
  integral_error h x (a.1.weaken hM) a.2
open scoped ComplexConjugate

theorem disk_scale (a : EdgeAnalytic F M) (c : ℂ) :
    ∀ n, diskCoeff (fun z => c * F z) n = c * diskCoeff F n := by
  refine unique_disk ((EdgeAnalytic.constant (le_refl ‖c‖)).times a)
    (fun n => c * diskCoeff F n) ?_
  filter_upwards [local_expansion a] with z hz
  simpa only [mul_assoc] using hz.mul_left c

theorem disk_sub (a : EdgeAnalytic F M) (b : EdgeAnalytic G N) :
    ∀ n, diskCoeff (fun z => F z - G z) n = diskCoeff F n - diskCoeff G n := by
  have r : EdgeAnalytic (fun z => F z - G z) (M+N) :=
    ⟨a.diff.sub b.diff,fun z hz => (norm_sub_le _ _).trans
      (add_le_add (a.bound z hz) (b.bound z hz))⟩
  refine unique_disk r (fun n => diskCoeff F n - diskCoeff G n) ?_
  filter_upwards [local_expansion a,local_expansion b] with z hz kz
  simpa only [sub_mul] using hz.sub kz

theorem disk_bar (a : EdgeAnalytic F M) (b : EdgeAnalytic G N)
    (e : ∀ z, G z = conj (F (conj z))) :
    ∀ n, diskCoeff G n = conj (diskCoeff F n) := by
  refine unique_disk b (fun n => conj (diskCoeff F n)) ?_
  have t : Tendsto (fun z : ℂ => conj z) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (Complex.continuous_conj.tendsto (0:ℂ))
  filter_upwards [t.eventually (local_expansion a)] with z hz
  rw [e z]
  simpa only [map_mul,map_pow,starRingEnd_self_apply] using Complex.hasSum_conj'.mpr hz

theorem Represents.scale_by (a : Represents h x F M) (c : Ball) :
    Represents h (scale c x) (fun z => exactValue h c * F z) (‖exactValue h c‖ * M) := by
  refine ⟨(EdgeAnalytic.constant (le_refl _)).times a.1, fun n hn => ?_⟩
  rw [row_scale,disk_scale a.1,a.2 n hn]

theorem Represents.sub (a : Represents h x F M) (b : Represents h y G N) :
    Represents h (subP x y) (fun z => F z - G z) (M+N) := by
  refine ⟨⟨a.1.diff.sub b.1.diff,fun z hz => (norm_sub_le _ _).trans
    (add_le_add (a.1.bound z hz) (b.1.bound z hz))⟩, fun n hn => ?_⟩
  rw [row_sub,disk_sub a.1 b.1,a.2 n hn,b.2 n hn]

theorem Represents.bar (a : Represents h x F M) (b : EdgeAnalytic G N)
    (e : ∀ z, G z = conj (F (conj z))) :
    Represents h (barP x) G N := by
  refine ⟨b,fun n hn => ?_⟩
  rw [row_bar,disk_bar a.1 b e,a.2 n hn]

#print axioms Represents.mul
#print axioms Represents.error
#print axioms Represents.bar
end
end Klein.Column
