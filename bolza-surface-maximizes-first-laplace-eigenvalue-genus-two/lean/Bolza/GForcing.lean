import GBalance
import GTensorEstimate

/-! # The weak solution satisfies all six forcing bounds -/
namespace Bolza.Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]

namespace WeakGraph
variable [CompleteSpace H] [CompleteSpace L] (D : WeakGraph H L)
    (U : H ≃ₗᵢ[ℝ] H) (V : L ≃ₗᵢ[ℝ] L)
    (inv : ∀ v : H × L, (U v.1,V v.2) ∈ D.space ↔ v ∈ D.space)
    (u : H) (du : L) (e Γ : H) (B : L)

variable {t z w : ℝ} (ht : 0 < t) (hT : t ≤ 0.04)
    (sol : (u,du) = D.solve (e-Γ,-B))
    (energy : ⟪du+B,du⟫_ℝ ≤ 0.535*t^2*‖u‖-2*(1-0.287*0.04^2)*‖u‖^2)
    (split : ‖subPart U e‖ ≤ 2*0.535*z*w*t^3)
    (anis : (1-0.535*0.04)/(1+0.535*0.04)*‖du‖^2 ≤ ⟪du+B,du⟫_ℝ ∧
      ‖B‖ ≤ Tensor.s t*t*‖du‖ ∧
      ‖addPart V B‖ ≤ Tensor.plus t z*t^2*‖du‖ + Tensor.s t*t*‖subPart V du‖)

include ht hT inv sol energy split anis in
theorem estimates :
    (D.responses U V u du e Γ B).Bounds t z w (Tensor.s t) (Tensor.plus t z) := by
  refine ⟨Tensor.s_nonneg ht hT,anis.1.trans energy,Tensor.s_bound ht hT,Tensor.plus_bound ht hT z,
    split,?_,(subPart_le V B).trans anis.2.1,le_rfl,anis.2.1,addPart_le U Γ,?_⟩
  · change ‖subPart U (e-Γ) - subPart U e‖ ≤ ‖Γ‖
    rw [show subPart U (e-Γ) - subPart U e = -subPart U Γ by
      simp only [subPart,map_sub]; module, norm_neg]
    exact subPart_le U Γ
  · rw [D.gradient_odd U V inv u du e Γ B sol]
    exact anis.2.2

#print axioms estimates
end WeakGraph
end
end Bolza.Green
