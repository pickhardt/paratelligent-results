import EighteenModesTiles
import GaussTriangle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integration of L² traces over the 96 hyperbolic triangles

Use ordinary hyperbolic area in the disk. The change of variables must
hold for integrable representatives, since changing a column on seams
may destroy continuity. We omit the collapsed radial edge before applying
the area formula and put it back only after Fubini. -/
namespace Bolza.Triangle
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 3000000

def weight (z : Plane) := 4/(1-radiusSq z)^2

def area (p q : ℝ) : Measure Plane :=
  (volume.restrict (triangle p q)).withDensity (fun z => ENNReal.ofReal (weight z))

theorem weight_nonneg (z : Plane) : 0 ≤ weight z := by
  unfold weight
  positivity

theorem weight_meas : Measurable (fun z => ENNReal.ofReal (weight z)) := by
  apply Measurable.ennreal_ofReal
  unfold weight radiusSq
  fun_prop

variable {p q : ℝ}

theorem pull {f : Plane → ℝ} (h : Integrable f (area p q)) :
    IntegrableOn (fun z => weight z*f z) (triangle p q) volume ∧
    (∫ z, f z ∂area p q) = ∫ z in triangle p q, weight z*f z := by
  have fin : ∀ᵐ z ∂volume.restrict (triangle p q), ENNReal.ofReal (weight z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi := (integrable_withDensity_iff_integrable_smul' weight_meas fin).mp h
  unfold area
  rw [integral_withDensity_eq_integral_toReal_smul weight_meas fin]
  simp only [ENNReal.toReal_ofReal (weight_nonneg _),smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

theorem Admissible.substitution_L1 (a : Admissible p q) (G : Plane → ℝ)
    (hg : IntegrableOn G (triangle p q) volume) :
    (∫ z in triangle p q, G z) =
      ∫ r in Icc (0:ℝ) 1, ∫ v in Icc (0:ℝ) 1, jac p q (r,v)*G (chart p q (r,v)) := by
  have m : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Icc
  have d : ∀ x ∈ rect, HasFDerivWithinAt (chart p q) (fderiv ℝ (chart p q) x) rect x :=
    fun x _ => (derivative p q x).1.hasFDerivAt.hasFDerivWithinAt
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [← a.image] at hg ⊢
  have int := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume m d a.inj G).mp hg
  have eq : (fun x => |(fderiv ℝ (chart p q) x).det| • G (chart p q x)) =ᵐ[volume.restrict rect]
      (fun x => jac p q x*G (chart p q x)) := by
    filter_upwards [ae_restrict_mem m] with x hx
    rw [(derivative p q x).2,abs_of_pos (a.jac_pos hx),smul_eq_mul]
  have hj : IntegrableOn (fun x => jac p q x * G (chart p q x)) rect volume :=
    Integrable.congr int eq
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume m d a.inj,integral_congr_ae eq,
    integral_Icc_eq_integral_Ioc]
  rw [Measure.volume_eq_prod ℝ ℝ] at hj ⊢
  exact setIntegral_prod _ hj

#print axioms Admissible.substitution_L1
end
end Bolza.Triangle

namespace Bolza.Quasi.Lens
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
attribute [local instance] Model.meas Model.finite

/-- Each chart is area preserving on the reference triangle. Distinct
closed pieces may touch on null sets. -/
structure TriangleCover (m : Model) (p q : ℝ) where
  valid : Triangle.Admissible p q
  chart : Fin 96 → Triangle.Plane → m.X
  tile : Fin 96 → Set m.X
  measurable : ∀ k, NullMeasurableSet (tile k) m.μ
  overlap : ∀ ⦃i j⦄, i ≠ j → AEDisjoint m.μ (tile i) (tile j)
  cover : (⋃ k, tile k) =ᵐ[m.μ] Set.univ
  maps : ∀ k, MeasurePreserving (chart k) (Triangle.area p q) (m.μ.restrict (tile k))

namespace TriangleCover
variable {m : Model} {p q : ℝ} (a : TriangleCover m p q)

def sum (g : m.X → ℝ) (z : Triangle.Plane) := ∑ k, g (a.chart k z)

theorem unfold_area (g : m.X → ℝ) (hg : Integrable g m.μ) :
    Integrable (a.sum g) (Triangle.area p q) ∧
    (∫ z, g z ∂m.μ) = ∫ z, a.sum g z ∂Triangle.area p q := by
  have h (k : Fin 96) : Integrable g ((Triangle.area p q).map (a.chart k)) := by
    rw [(a.maps k).map_eq]
    exact hg.integrableOn
  have i (k : Fin 96) : Integrable (fun z => g (a.chart k z)) (Triangle.area p q) :=
    (h k).comp_aemeasurable (a.maps k).measurable.aemeasurable
  unfold sum
  refine ⟨integrable_finset_sum _ (f := fun k z => g (a.chart k z)) (fun k _ => i k),?_⟩
  rw [integral_finset_sum _ (f := fun k z => g (a.chart k z)) (fun k _ => i k)]
  have u := integral_iUnion_ae (f:=g) a.measurable a.overlap hg.integrableOn
  rw [setIntegral_congr_set a.cover,setIntegral_univ,tsum_fintype] at u
  rw [u]
  apply Finset.sum_congr rfl
  intro k _
  rw [← (a.maps k).map_eq]
  exact integral_map (a.maps k).measurable.aemeasurable (h k).aestronglyMeasurable

def tiles : Tiles m where
  atPoint k x y := a.chart k (Triangle.chart p q (x,y))
  density x y := Triangle.jac p q (x,y) * (4/(1-Triangle.radiusSq (Triangle.chart p q (x,y)))^2)
  transfer := by
    intro g hg
    obtain ⟨i,e⟩ := a.unfold_area g hg
    obtain ⟨j,f⟩ := Triangle.pull i
    rw [e,f,a.valid.substitution_L1 _ j]
    simp only [sum,Triangle.weight,mul_assoc]

#print axioms unfold_area
#print axioms tiles
end TriangleCover
end
end Bolza.Quasi.Lens
