import WCutoff
import MirrorQuadraticMetric

/-! # A neighboring value in the centered tangent frame

The transition to the reference lens may permute the three rows
and rotate or reflect their complex components. The same frame
change acts on both values, so the certified discrepancy applies.
-/
namespace Bolza.Quasi.Weight
open Mirror Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

def reflected (i : ℕ) (w : ℂ) : ℂ :=
  let t := star (Q.atlas (2-i) (-star w))
  if i = 1 then -t else t

/-- The equality case covers a missing neighbor. An active neighbor
is described on the common lens and evaluated on a unit tangent. -/
def Aligned (a b : ℂ) : Prop :=
  a = b ∨ ∃ (i : Fin 3) (w u : ℂ) (R : ℂ ≃ₗᵢ[ℝ] ℂ),
    ‖w‖ < 1 ∧ ‖mobius w‖^2 ≤ 0.23 ∧ ‖mobius (-star w)‖^2 ≤ 0.23 ∧
    Tangent w u ∧ a = R (Q.atlas i.val w * u^2) ∧ b = R (reflected i.val w * u^2)

theorem Aligned.close {a b : ℂ} (h : Aligned a b) : ‖b-a‖ ≤ 0.00000000001 := by
  rcases h with eq | ⟨i,w,u,R,hw,f,g,t,rfl,rfl⟩
  · rw [eq,sub_self,norm_zero]
    norm_num
  have est := Q.tangent hw f g (fun _ => u)
    (fun _ _ => (tangent_iff hw).mp t)
  have hi : i.val ∈ range 3 := mem_range.mpr i.isLt
  have e : ‖Q.error i.val w * u^2‖ ≤ (1:ℝ) / 10^11 :=
    (single_le_sum (f:=fun j => ‖Q.error j w * u^2‖)
      (fun _ _ => norm_nonneg _) hi).trans est
  rw [norm_sub_rev,← map_sub,R.norm_map,← sub_mul]
  exact e.trans (by norm_num)

#print axioms Aligned.close
end
end Bolza.Quasi.Weight
