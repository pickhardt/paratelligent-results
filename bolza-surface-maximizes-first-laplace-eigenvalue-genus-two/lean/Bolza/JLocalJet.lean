import JLocalBase
import JChart

/-! # Pure holomorphic derivatives at the center

The connection coefficient is divisible by the conjugate variable.
Differentiating in the holomorphic direction preserves this factor. Hence
every pure holomorphic derivative at the center discards the connection,
even when intermediate raised fields are no longer holomorphic. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {F G H : ℂ → ℂ}

def pureAt : ℕ → (ℂ → ℂ) → ℂ
  | 0, F => F 0
  | k+1, F => pureAt k (D (-I) F)

theorem pureAt_congr (e : F =ᶠ[𝓝 0] G) (k : ℕ) : pureAt k F = pureAt k G := by
  induction k generalizing F G with
  | zero => exact e.self_of_nhds
  | succ k ih =>
    rw [pureAt,pureAt]
    apply ih
    filter_upwards [e.eventuallyEq_nhds] with z hz using D_at _ hz

private theorem partial_smooth (h : ContDiffAt ℝ ∞ F 0) : ContDiffAt ℝ ∞ (D (-I) F) 0 := by
  have a := h.fderiv_right (m:=∞) le_rfl
  exact ((a.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (a.clm_apply contDiffAt_const))).mul contDiffAt_const

private theorem partial_near (h : ContDiffAt ℝ ∞ F 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ F z := by
  have a : ContDiffAt ℝ 1 F 0 := h.of_le (by simp)
  filter_upwards [a.eventually (by norm_num)] with z hz using hz.differentiableAt le_rfl

private theorem pureAt_drop (g : ContDiffAt ℝ ∞ G 0) (h : ContDiffAt ℝ ∞ H 0) (k : ℕ) :
    pureAt k (fun z => G z - conj z * H z) = pureAt k G := by
  induction k generalizing G H with
  | zero => simp [pureAt]
  | succ k ih =>
    rw [pureAt,pureAt]
    refine (pureAt_congr ?_ k).trans (ih (partial_smooth g) (partial_smooth h))
    filter_upwards [partial_near g,partial_near h] with z hg hh
    have d : DifferentiableAt ℝ (fun z : ℂ => conj z) z := conjCLE.differentiableAt
    rw [D_sub _ hg (d.mul hh),D_mul _ d hh,D_conj,neg_mul_neg,I_mul_I]
    ring

theorem pureAt_raise (h : ContDiffAt ℝ ∞ F 0) (k n : ℕ) :
    pureAt k (raiseLocal n F) = pureAt (k+1) F := by
  let H (z : ℂ) := ((n:ℂ) * 2) * (gap z)⁻¹ * F z
  have a : ContDiffAt ℝ ∞ gap 0 :=
    contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)
  have b : ContDiffAt ℝ ∞ H 0 :=
    (contDiffAt_const.mul (a.inv (by simp [gap]))).mul h
  have e : raiseLocal n F = fun z => D (-I) F z - conj z * H z := by
    funext z
    unfold raiseLocal connection H
    ring
  rw [e,pureAt_drop (partial_smooth h) b,pureAt]

private theorem pureAt_of_deriv (h : AnalyticAt ℂ F 0) (k n : ℕ) :
    pureAt k (repeated F n) = repeated F (n+k) 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e : D (-I) (repeated F n) =ᶠ[𝓝 0] repeated F (n+1) := by
      filter_upwards [(repeated_analytic h n).eventually_analyticAt] with z hz
      exact hol_hol hz.differentiableAt
    rw [pureAt,pureAt_congr e,ih,show n+1+k = n+k.succ by omega]

theorem pureAt_analytic (h : AnalyticAt ℂ F 0) (k : ℕ) :
    pureAt k F = repeated F k 0 := by
  simpa only [repeated,Nat.zero_add] using pureAt_of_deriv h k 0

#print axioms pureAt_raise
#print axioms pureAt_analytic
end
end Bolza.Crossing.DiskOps

