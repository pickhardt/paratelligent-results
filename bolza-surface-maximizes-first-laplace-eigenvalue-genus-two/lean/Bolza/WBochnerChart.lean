import WBochnerDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The curvature term for the Poincaré metric

For the metric ρ |dz|² the coefficient of a section of Kˢ carries
weight ρ^(1-s) against coordinate area. Write L for ρ⁻¹ ∂̄. Integration
by parts gives the formal adjoint at weight s as
(s-1) (∂ log ρ) f - ∂f. We calculate the commutator at each point of
the unit disk, using ρ⁻¹ = (1 - |z|²)² / 4. -/
namespace Bolza.Poincare
open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def gap (z : ℂ) := 1 - z * conj z
def metricInv (z : ℂ) := (gap z * gap z) * (1/4)
def connection (z : ℂ) := 2 * conj z * (gap z)⁻¹
def lower (f : ℂ → ℂ) (z : ℂ) := metricInv z * D I f z
def adj1 (f : ℂ → ℂ) (z : ℂ) := -D (-I) f z
def adj2 (f : ℂ → ℂ) (z : ℂ) := connection z * f z - D (-I) f z

variable {z : ℂ}

theorem gap_ne (h : ‖z‖ < 1) : gap z ≠ 0 := by
  have b := pow_lt_one₀ (norm_nonneg z) h (show 2 ≠ 0 by decide)
  rw [gap,mul_conj,normSq_eq_norm_sq]
  exact sub_ne_zero.mpr (by exact_mod_cast b.ne')

private theorem conj_diff : DifferentiableAt ℝ (fun w : ℂ => conj w) z :=
  conjCLE.differentiableAt

private theorem gap_diff : DifferentiableAt ℝ gap z :=
  (differentiableAt_id'.mul conj_diff).const_sub _

private theorem metric_diff : DifferentiableAt ℝ metricInv z :=
  (gap_diff.mul gap_diff).mul_const _

private theorem connection_diff (h : ‖z‖ < 1) : DifferentiableAt ℝ connection z :=
  (conj_diff.const_mul _).mul (gap_diff.inv (gap_ne h))

private theorem gapDeriv (k : ℂ) :
    D k gap z = -(z * ((1 + k * (-I)) * (1/2)) + conj z * ((1 + k * I) * (1/2))) := by
  unfold gap
  rw [D_sub k (differentiableAt_const 1) (differentiableAt_id'.mul conj_diff),
    D_mul k differentiableAt_id' conj_diff,D_const,D_conj,D_id,zero_sub]

theorem gapBar : D I gap z = -z := by
  rw [gapDeriv,mul_neg,I_mul_I]
  ring

theorem gapHol : D (-I) gap z = -conj z := by
  rw [gapDeriv,neg_mul_neg,neg_mul,I_mul_I]
  ring

private theorem times_gap (h : ‖z‖ < 1) : gap z * connection z = 2 * conj z := by
  rw [connection]
  field_simp [gap_ne h]

theorem connection_bar (h : ‖z‖ < 1) : metricInv z * D I connection z = 1/2 := by
  have germ : (fun w => gap w * connection w) =ᶠ[𝓝 z] fun w => 2 * conj w := by
    filter_upwards [isOpen_lt continuous_norm (continuous_const (y:=1)) |>.mem_nhds h]
      with w hw using times_gap hw
  have a : D I (fun w => gap w * connection w) z = D I (fun w => 2 * conj w) z := by
    unfold D
    rw [germ.fderiv_eq]
  rw [D_mul I gap_diff (connection_diff h),D_mul I (differentiableAt_const 2) conj_diff,
    D_const,D_conj,mul_neg,I_mul_I,gapBar] at a
  have b : gap z * (gap z * D I connection z) = 2 := by
    have c : gap z + z * conj z = 1 := sub_add_cancel _ _
    linear_combination gap z * a + z * times_gap h + 2 * c
  unfold metricInv
  linear_combination b / 4

theorem metric_hol (h : ‖z‖ < 1) : D (-I) metricInv z = -(metricInv z * connection z) := by
  unfold metricInv
  rw [D_mul (-I) (gap_diff.mul gap_diff) (differentiableAt_const _),
      D_mul (-I) gap_diff gap_diff,D_const,gapHol]
  linear_combination gap z * times_gap h / 4

theorem commutator {f : ℂ → ℂ} (h : ‖z‖ < 1) (hf : ContDiffAt ℝ 2 f z) :
    lower (adj2 f) z = adj1 (lower f) z + (1/2) * f z := by
  have df := hf.differentiableAt (by norm_num)
  unfold lower adj1 adj2
  rw [D_sub I ((connection_diff h).mul df) (D_diff (-I) hf),
      D_mul I (connection_diff h) df,D_mul (-I) metric_diff (D_diff I hf),
      D_commute I (-I) hf,metric_hol h]
  linear_combination f z * connection_bar h

#print axioms commutator
end
end Bolza.Poincare
