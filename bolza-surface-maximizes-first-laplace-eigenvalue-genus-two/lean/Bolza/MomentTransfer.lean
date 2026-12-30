import MomentSquare
import MomentCubic
import NineteenTilesAE
import NineteenActionTile

/-! # A single integration lemma for the five contractions

A density is computed in an orthonormal frame. Pull it through the
triangle cover and use invariance before substituting the base-sector
formula. The normalization is constant, so it commutes with both
integrals. The collapsed edge has measure zero. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens First.Fields
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
attribute [local instance] Model.meas Model.finite
variable {m : Model}

theorem rect_ae : ∀ᵐ x ∂line, ∀ᵐ y ∂line, (x,y) ∈ Triangle.rect := by
  have hx : ∀ᵐ x ∂line, x ∈ Set.Ioc (0:ℝ) 1 := by
    unfold line
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [hx] with x xh
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with y yh
  exact ⟨xh,yh⟩

def OnTiles (a : TriangleCover m Triangle.P Triangle.Q)
    (r : TrialIntegrals) (f : m.X → State) : Prop :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line, ∀ k,
    (f (a.tiles.atPoint k x y)).Same (reference r x y)

theorem OnTiles.transfer {a : TriangleCover m Triangle.P Triangle.Q}
    {r : TrialIntegrals} {f : m.X → State} (h : OnTiles a r f)
    (P : State → ℝ) (eq : ∀ {s t : State}, s.Same t → P s = P t)
    (hi : Integrable (fun z => P (f z)) m.μ) (G : ℝ → ℝ → ℝ) (D : ℝ)
    (base : ∀ x y, defect x y ≠ 0 →
      Cub.Trace.area x y * 96 * P (reference r x y) = G x y / D) :
    (∫ z, P (f z) ∂m.μ) = squareMoment G / D := by
  rw [a.tiles.transfer _ hi,squareMoment,← integral_div]
  apply integral_congr_ae
  filter_upwards [h,rect_ae] with x hx hxt
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [hx,hxt] with y hy hyt
  have k (j : Fin 96) : P (f (a.tiles.atPoint j x y)) = P (reference r x y) := eq (hy j)
  simp only [k,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_assoc]
  exact base x y (defect_ne x y hyt)

#print axioms OnTiles.transfer
end
end Bolza.Moment
