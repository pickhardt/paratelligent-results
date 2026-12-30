import XArcs
import XMask
import NTProducts

/-! # The stress matrix on the selected banks
The two off-diagonal products are integrable by the L² estimate.
Summing them before changing variables permits an almost-everywhere
comparison with the gallery density, without choosing values at vertices. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 38000

def Represents (x : Bundle) (D : Gallery.Readout) : Prop :=
  ∀ (b : Fin 36) (n : Bool) (i : Fin 8), ∀ᵐ y ∂volume.restrict Atlas.interval,
    x n i (port b).2 (onPort b y) = (Glass.gauge b y : ℂ) * D b n i y

private def cross (x : Bundle) (i j : Fin 8) (r : Bool) (p : Sides) : ℂ :=
  x false i r p * conj (x true j r p) + x true i r p * conj (x false j r p)

private theorem cross_integrable (x : Bundle) (i j : Fin 8) (r : Bool) :
    Integrable (cross x i j r) ν :=
  (inner_integrable x x false true i j r).add (inner_integrable x x true false i j r)

private theorem cross_sum (x : Bundle) (i j : Fin 8) :
    ⟪keepBlock x true j,keepBlock x false i⟫_ℂ + ⟪keepBlock x false j,keepBlock x true i⟫_ℂ =
    ∑ b : Fin 36, ∫ y in (-1:ℝ)..1, picked (cross x i j) b y := by
  rw [restrict_inner,restrict_inner,←sum_add_distrib,
    ←sum_picked _ (cross_integrable x i j)]
  exact sum_congr rfl fun r _ =>
    (integral_add (inner_integrable x x false true i j r).integrableOn
      (inner_integrable x x true false i j r).integrableOn).symm

private theorem cross_on_port {x : Bundle} {D : Gallery.Readout} (h : Represents x D)
    (i j : Fin 8) (b : Fin 36) :
    (∫ y in (-1:ℝ)..1, picked (cross x i j) b y) = Gallery.contribution D i j b := by
  rw [Gallery.contribution,←intervalIntegral.integral_div,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet Atlas.interval from measurableSet_Icc),
    h b false i,h b true j,h b true i,h b false j] with y hy a c d e
  rw [picked,cross,smul_add,a,c,d,e]
  exact Glass.Isometry.point D i j b (mem_range.mpr b.isLt) y (abs_le.mpr hy)

theorem stress {x : Bundle} {D : Gallery.Readout} (h : Represents x D)
    (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    ⟪keepBlock x true ⟨j,hj⟩,keepBlock x false ⟨i,hi⟩⟫_ℂ +
      ⟪keepBlock x false ⟨j,hj⟩,keepBlock x true ⟨i,hi⟩⟫_ℂ =
    ∑ b ∈ range 36, Gallery.contribution D i j b := by
  rw [cross_sum,←Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun b _ => cross_on_port h ⟨i,hi⟩ ⟨j,hj⟩ b

#print axioms stress
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
