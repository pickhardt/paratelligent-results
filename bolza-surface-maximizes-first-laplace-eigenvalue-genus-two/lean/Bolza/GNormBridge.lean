import GForcing
import GJac

/-! # Identifying the four normalized norms in the marked measure

The same weak inverse is used for the scalar response and the solution of
the curvature equation. This identifies the remainder even when pullback
by the lifted inversion does not square to the identity.
-/
namespace Bolza.Green
open MeasureTheory MassField
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

local notation "L" => ContinuousMap.toLp 2 μ ℝ
local notation "H" => Lp ℝ 2 μ
local notation "K" => Lp ℂ 2 μ

theorem norm_bridge (D : WeakGraph H K) (J : C(X,X)) (mp : MeasurePreserving J μ μ)
    (U : H ≃ₗᵢ[ℝ] H) (V : K ≃ₗᵢ[ℝ] K)
    (coeU : ∀ f, U f = Lp.compMeasurePreserving J mp f)
    (inv : ∀ v : H × K, (U v.1,V v.2) ∈ D.space ↔ v ∈ D.space)
    (u e m F : C(X,ℝ)) (du B : K)
    {t z w : ℝ} (ht : 0 < t) (hT : t ≤ 0.04)
    (hu : ∀ x, 0 ≤ u x) (he : ∀ x, e x ≤ 0.287*0.04^2)
    (hm : ∀ x, m x = (1-e x)*Real.exp (2*u x))
    (cap : ‖L e‖ ≤ 0.535*t^2)
    (split : ‖L (part J (-1) e)‖ ≤ 2*0.535*z*w*t^3)
    (Rlaw : L F = (2:ℝ) • (D.solve (L e,0)).1)
    (mem : (L u,du) ∈ D.space)
    (test : ∀ v ∈ D.space, ⟪du+B,v.2⟫_ℝ = ⟪L (1-m),v.1⟫_ℝ)
    (anis : (1-0.535*0.04)/(1+0.535*0.04)*‖du‖^2 ≤ ⟪du+B,du⟫_ℝ ∧
      ‖B‖ ≤ Tensor.s t*t*‖du‖ ∧
      ‖addPart V B‖ ≤ Tensor.plus t z*t^2*‖du‖ + Tensor.s t*t*‖subPart V du‖) :
    ∃ sys : System t z w,
      areaInt μ ((part J 1 (m-1-(F-e)))^2) = (sys.rPlus*t^4)^2 ∧
      areaInt μ ((part J (-1) (F-e))^2) = (sys.m2*t^3)^2 ∧
      areaInt μ ((m-1-(F-e))^2) = (sys.r*t^3)^2 ∧
      (∫ x, ((m-1-(2:ℝ) • u+e) x)^2 ∂μ) = (sys.G*t^4)^2 := by
  let Γ := m-1-(2:ℝ) • u+e
  have bal : L (1-m) = L e - L Γ - (2:ℝ) • L u := by
    simp only [Γ,map_sub,map_smul,map_add]
    module
  have energy := (test _ mem).trans_le (test_bound μ u e m hu he hm cap)
  rw [bal] at test
  have sol := D.identify (L u) du (L e) (L Γ) B mem test
  rw [lp_part μ J mp,neg_one_smul,← sub_eq_add_neg,← coeU] at split
  let P := D.responses U V (L u) du (L e) (L Γ) B
  have bounds := D.estimates U V inv (L u) du (L e) (L Γ) B ht hT sol energy
    (z:=z) (w:=w) split anis
  have hr : L (m-1-(F-e)) = P.full.residual := by
    rw [D.residual_full U V (L u) du (L e) (L Γ) B sol]
    simp only [Γ,map_sub,map_smul,map_add,Rlaw]
    module
  refine ⟨P.normalize ht bounds,?_,?_,?_,?_⟩
  · rw [P.norm_even ht bounds,← lp_area_sq,lp_part μ J mp,one_smul,← coeU,hr,
      D.residual_even U V inv (L u) du (L e) (L Γ) B]
    rfl
  · rw [P.norm_m2 ht bounds,← lp_area_sq,lp_part μ J mp,neg_one_smul,← sub_eq_add_neg,
      ← coeU,map_sub,Rlaw]
    change ‖subPart U ((2:ℝ) • (D.solve (L e,0)).1 - L e)‖^2 = _
    rw [D.minus_quadratic U V inv (L u) du (L e) (L Γ) B,norm_neg]
  · rw [P.norm_r ht bounds,← lp_area_sq,hr]
  · rw [P.norm_gamma ht bounds,← lp_integral_sq]
    rfl

#print axioms norm_bridge
end
end Bolza.Green
