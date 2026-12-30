import LJac
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

def inside : Set Plane := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1
def border := Q \ inside

theorem negligible : volume border = 0 := by
  have eq : (volume : Measure Plane).restrict inside = volume.restrict Q := by
    rw [← square_eq,Measure.volume_eq_prod ℝ ℝ,inside,← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc]
  have m : MeasurableSet inside := (isOpen_Ioo.prod isOpen_Ioo : IsOpen inside).measurableSet
  have h := congrArg (fun ν : Measure Plane => ν insideᶜ) eq
  change (volume.restrict inside) insideᶜ = (volume.restrict Q) insideᶜ at h
  rw [Measure.restrict_apply m.compl,Measure.restrict_apply m.compl,compl_inter_self,measure_empty] at h
  exact (show volume (Q ∩ insideᶜ) = 0 by rw [inter_comm]; exact h.symm)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}

theorem Patch.regular (b : Patch ell) (u : Projection μ ell) :
    ∀ᵐ x ∂μ, ∀ p ∈ Q, b.f u p = x → p ∈ inside := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have co : IsCompact border := compact.diff (isOpen_Ioo.prod isOpen_Ioo)
  have sub : border ⊆ Q := diff_subset
  have d : DifferentiableOn ℝ b.φ border := fun p _ => (b.smooth p).differentiableWithinAt
  have n := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d negligible
  have z : μ (b.f u '' border) = 0 := by
    rw [Patch.f,image_comp,← Measure.restrict_eq_zero,
      u.volumeLaw _ (co.image b.cont) ((b.embed u).mono (image_mono sub)),
      Measure.restrict_eq_zero.mpr n,withDensity_zero_left,Measure.map_zero]
  filter_upwards [ae_iff.mpr (show μ {x | ¬x ∉ b.f u '' border} = 0 by simpa only [not_not,setOf_mem_eq] using z)] with x hx
  exact fun p hp e => by_contra fun t => hx ⟨p,⟨hp,t⟩,e⟩

#print axioms Patch.regular

end Patches
end
end Klein.Spline.Deck
