import FourteenColumn
import FourteenColumnAngle

/-! The angular Jensen estimate applies on all but finitely many circles.
The zero numerator is allowed. The area normalization here is dA/(2π). -/
namespace Bolza.Column
open MeasureTheory Set Real Filter
noncomputable section
set_option maxHeartbeats 1500000

def polarWeight (p : Quintic) (α β : ℂ) (r : ℝ) :=
  r * ((∫ t, ‖α + β*((r:ℂ)*arc 1 t)‖^2 / ‖p.eval ((r:ℂ)*arc 1 t)‖ ∂circleMeasure)/(2*π))

def Polar (p : Quintic) (α β : ℂ) (M : ℝ) : Prop :=
  (∃ z : Fin 5 → ℂ, (∀ x, p.eval x = ∏ i, (x - z i)) ∧ (∀ i, ‖z i‖ ≤ 1)) ∧
  IntegrableOn (polarWeight p α β) (Ioi 0) ∧ M = ∫ r in Ioi (0:ℝ), polarWeight p α β r

theorem Polar.radial {p : Quintic} {α β : ℂ} {M : ℝ} (h : Polar p α β M) : Radial p α β M := by
  obtain ⟨⟨z,e,l⟩,hf,he⟩ := h
  refine ⟨z,polarWeight p α β,e,l,hf,he,?_⟩
  have q (r:ℝ): polarWeight p α β r =
      r * ((∫ t, quotient α (β*(r:ℂ)) (r:ℂ) z t ∂circleMeasure)/(2*π)) := by
    unfold polarWeight quotient
    simp_rw [e,norm_prod,sub_eq_neg_add,mul_assoc]
  have avoid (s : ℝ) : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r ≠ s := by
    apply ae_restrict_of_ae
    rw [ae_iff]
    simp
  have v : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ i, r ≠ ‖z i‖ := ae_all_iff.mpr (fun i => avoid ‖z i‖)
  filter_upwards [v,avoid (‖α‖/‖β‖),ae_restrict_mem measurableSet_Ioi] with r hv hab hr
  have hp : 0 < r := hr
  have pos : 0 ≤ polarWeight p α β r := by
    unfold polarWeight
    exact mul_nonneg hp.le (div_nonneg (integral_nonneg (fun t =>
      div_nonneg (sq_nonneg _) (norm_nonneg _))) (by positivity))
  refine ⟨pos,?_⟩
  have prod : 0 < product z r := Finset.prod_pos (fun _ _ => lt_max_of_lt_left hp)
  by_cases w : ‖α‖ = ‖β‖ * r
  · have hβ : ‖β‖ = 0 := by
      by_contra d
      exact hab ((eq_div_iff d).mpr (by rw [w,mul_comm]))
    rw [w,hβ,zero_mul,max_self,zero_pow (by decide : 2≠0),mul_zero]
    exact mul_nonneg pos prod.le
  have R : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]
  have W := quotient_mean (a:=α) (b:=β*(r:ℂ)) (d:=(r:ℂ)) (u:=z)
    (by rwa [norm_mul,R]) (by rwa [R]) (fun i => by rw [R]; exact (hv i).symm)
  rw [norm_mul,R] at W
  rw [q r,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ prod).mp W) hp.le

#print axioms Polar.radial
end
end Bolza.Column
