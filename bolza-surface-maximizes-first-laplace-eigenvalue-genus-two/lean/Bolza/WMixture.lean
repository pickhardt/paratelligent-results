import WNearby
import WCutoffLens

/-! # From unnormalized cutoff values to the comparison mixture

The essential geometric condition is that each active disk supplies
a value in the same tangent frame as the comparison polynomial.
Inactive disks do not need any identification. -/
namespace Bolza.Quasi.Weight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000

/-- The representation of a six-disk value before normalization. -/
def Placement (u v : ℂ) : Prop :=
  ∃ (w : Fin 6 → ℝ) (t : Fin 6 → ℂ), (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
    (∀ i, w i ≠ 0 → Aligned u (t i)) ∧ v = (∑ i, w i)⁻¹ • ∑ i, w i • t i

theorem Placement.mixture {u v : ℂ} (h : Placement u v) : mixture u v := by
  obtain ⟨w,t,p,⟨i,hp⟩,e,rfl⟩ := h
  have pos : 0 < ∑ j, w j :=
    hp.trans_le (Finset.single_le_sum (f:=w) (fun j _ => p j) (Finset.mem_univ i))
  refine ⟨fun j => (∑ i, w i)⁻¹ * w j,t,
    fun j => mul_nonneg (inv_nonneg.mpr pos.le) (p j),?_,?_,?_⟩
  · rw [← Finset.mul_sum,inv_mul_cancel₀ pos.ne']
  · intro j hn
    exact (e j (right_ne_zero_of_mul hn)).close
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

theorem Placement.bound {u v : ℂ} (h : Placement u v) : ‖v-u‖ ≤ 0.00000000001 :=
  h.mixture.bound

#print axioms Placement.mixture
#print axioms Placement.bound
end
end Bolza.Quasi.Weight
