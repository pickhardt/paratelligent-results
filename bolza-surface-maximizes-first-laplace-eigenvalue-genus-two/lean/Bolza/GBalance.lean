import GSym
import GNormalize

/-! # Recovering the errors by uniqueness in the weak equation -/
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

def responses : Responses H L where
  u := u
  du := du
  Γ := Γ
  e := subPart U e
  q := (D.solve (subPart U e,0)).1
  dq := (D.solve (subPart U e,0)).2
  quadratic := D.scalar _
  grad := D.separate (subPart U (e-Γ)) (subPart V B)
  full := D.separate Γ B
  even := D.separate (addPart U Γ) (addPart V B)

theorem solve_difference (a : H) (b : L) :
    D.solve (a,-b) = D.solve (a,0) - D.solve (0,b) := by
  rw [← map_sub]
  simp

theorem identify (mem : (u,du) ∈ D.space)
    (test : ∀ v ∈ D.space, ⟪du+B,v.2⟫_ℝ = ⟪e-Γ-(2:ℝ) • u,v.1⟫_ℝ) :
    (u,du) = D.solve (e-Γ,-B) := by
  apply D.unique _ mem
  intro v hv
  have k := test v hv
  rw [inner_add_left,inner_sub_left,real_inner_smul_left] at k
  simp only [inner_neg_left]
  linarith only [k]

variable (sol : (u,du) = D.solve (e-Γ,-B))
local notation "P" => D.responses U V u du e Γ B

include inv sol in
theorem gradient_odd :
    (P).grad.df - (P).grad.dh = subPart V du := by
  change (D.solve (subPart U (e-Γ),0)).2 - (D.solve (0,subPart V B)).2 = _
  have z := D.odd_solution U V inv (e-Γ) B
  rw [← sol,D.solve_difference] at z
  exact z

include sol in
theorem residual_full :
    (P).full.residual = ((2:ℝ) • u - e + Γ) - ((2:ℝ) • (D.solve (e,0)).1 - e) := by
  have z := congrArg Prod.fst sol
  rw [D.solve_difference,show (e-Γ,(0:L)) = (e,0)-(Γ,0) by simp,map_sub] at z
  change u = (D.solve (e,0)).1 - (D.solve (Γ,0)).1 - (D.solve (0,B)).1 at z
  change (Γ - (2:ℝ) • (D.solve (Γ,0)).1) - (2:ℝ) • (D.solve (0,B)).1 = _
  rw [z]
  module

include inv in
theorem minus_quadratic :
    subPart U ((2:ℝ) • (D.solve (e,0)).1 - e) = - ((P).e - (2:ℝ) • (P).q) := by
  change _ = - (subPart U e - (2:ℝ) • (D.solve (subPart U e,0)).1)
  rw [D.odd_scalar U V inv]
  simp only [subPart,map_sub,map_smul]
  module

include inv in
theorem residual_even :
    (P).even.residual = addPart U (P).full.residual :=
  D.even_residual U V inv Γ B

#print axioms identify
#print axioms gradient_odd
#print axioms residual_full
#print axioms minus_quadratic
#print axioms residual_even
end WeakGraph
end
end Bolza.Green
