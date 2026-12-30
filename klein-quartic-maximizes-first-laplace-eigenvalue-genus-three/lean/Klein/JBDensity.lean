import JBWave
/-! # Identifying the coefficient certificate with the norm of a wave sum -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles.Channels
open KDensity
open scoped InnerProductSpace ComplexConjugate
variable (b : Channels) (e : ℤ) (z : Point)
def prod (i j : ℕ) := (⟪b.series e z i,b.series e z j⟫_ℂ).re

theorem prod_eq (i j : ℕ) :
    b.prod e z i j = R e i z.r * R e j z.r * (⟪b.wave z i,b.wave z j⟫_ℂ).re := by
  rw [prod,series,series,inner_smul_left,inner_smul_right]
  simp [mul_assoc]

theorem upper : ‖b.total e z‖^2 = ∑ d ∈ range 20, diag (b.prod e z) d := by
  have eq : ‖b.total e z‖^2 = (⟪b.total e z,b.total e z⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change _ = ((‖b.total e z‖:ℂ)^2).re
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [eq,total,sum_inner]
  simp only [inner_sum,Complex.re_sum]
  apply group (b.prod e z)
  · intro i j
    unfold prod
    rw [← inner_conj_symm (𝕜:=ℂ)]
    exact Complex.conj_re _
  · intro i _ j _ h k
    rw [b.prod_eq,wave,wave,inner_smul_left,inner_smul_right,b.diff i j (by omega)]
    simp

theorem diagonal (d : ℕ) :
    diag (b.prod e z) d = (copies d:ℝ) * (∑ p ∈ range 171, part e d p z) := by
  let t (i p : ℕ) := (momentR d i false * cos (phase d z) - momentR d i true * sin (phase d z)) *
    (coeffPair e d p i * z.r^degree e d p)
  have q (i : ℕ) (hi : i ∈ range (count d)) :
      b.prod e z i (i+7*d) = ∑ p ∈ range 171, t i p := by
    rw [b.prod_eq,b.along,multiply e d i hi,mul_comm]
    exact (mul_sum _ _ _)
  rw [diag,sum_congr rfl q,sum_comm]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold part raw im
  rw [sum_mul,sum_mul,← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  unfold t
  ring

theorem identity : ‖b.total e z‖^2 = field e z := by
  rw [b.upper]
  exact sum_congr rfl (fun d _ => b.diagonal e z d)

#print axioms identity
end Tiles.Channels
end
end Klein.Stability
