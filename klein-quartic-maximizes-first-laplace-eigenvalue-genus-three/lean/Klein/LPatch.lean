import JTorus
import Mathlib.MeasureTheory.Function.Jacobian

/-! # The local area formula on the hyperboloid

The only measure identity for a covering projection concerns
injective compact sets in the entire spatial plane. The rectangular
changes of variables will be proved for the actual maps. -/
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

abbrev Plane := ℝ × ℝ
def Q : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
theorem compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
theorem square_eq : square = volume.restrict Q := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod_restrict _ _

def separation (p q : Plane) := time p * time q - p.1*q.1 - p.2*q.2
def weight (p : Plane) := ENNReal.ofReal (density p)

theorem measurable_weight : Measurable weight := by
  unfold weight density
  fun_prop

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell : ℝ}

structure Projection (μ : Measure X) (ell : ℝ) where
  proj : Plane → X
  measurable : Measurable proj
  images : ∀ D, IsCompact D → MeasurableSet (proj '' D)
  displacement : ∀ p q, proj p = proj q → p ≠ q → cosh ell ≤ separation p q
  volumeLaw : ∀ D, IsCompact D → InjOn proj D →
    μ.restrict (proj '' D) = Measure.map proj ((volume.restrict D).withDensity weight)

structure Patch (ell : ℝ) where
  φ : Plane → Plane
  smooth : ∀ p, DifferentiableAt ℝ φ p
  injective : InjOn φ Q
  small : ∀ p ∈ Q, ∀ q ∈ Q, separation (φ p) (φ q) < cosh ell

namespace Patch
variable (b : Patch ell) (u : Projection μ ell)
def f := u.proj ∘ b.φ
def region := b.f u '' Q
def inv := Function.invFunOn (b.f u) Q
def push (h : Plane → ℝ) := (b.region u).indicator (h ∘ b.inv u)

theorem cont : Continuous b.φ := continuous_iff_continuousAt.mpr fun _ =>
  (b.smooth _).continuousAt

theorem embed : InjOn u.proj (b.φ '' Q) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ e
  exact by_contra fun n => not_le_of_gt (b.small p hp q hq) (u.displacement _ _ e n)

theorem inj : InjOn (b.f u) Q := (b.embed u).comp b.injective (mapsTo_image _ _)

theorem image : MeasurableSet (b.region u) := by
  rw [region,f,image_comp]
  exact u.images _ (compact.image b.cont)

theorem push_apply (h : Plane → ℝ) {p : Plane} (hp : p ∈ Q) :
    b.push u h (b.f u p) = h p := by
  rw [push,indicator_of_mem (show b.f u p ∈ b.region u from mem_image_of_mem _ hp),
    Function.comp_apply,inv,(b.inj u).leftInvOn_invFunOn hp]

theorem push_meas {h : Plane → ℝ} (ch : Continuous h) : Measurable (b.push u h) := by
  classical
  apply measurable_of_isClosed
  intro B hB
  have e : b.push u h ⁻¹' B = b.f u '' (Q ∩ h ⁻¹' B) ∪
      (if (0:ℝ) ∈ B then (b.region u)ᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ b.region u
    · obtain ⟨p,hp,rfl⟩ := hx
      rw [mem_preimage,b.push_apply u _ hp]
      constructor
      · intro a
        exact Or.inl ⟨p,⟨hp,a⟩,rfl⟩
      · rintro (⟨q,⟨hq,hv⟩,e⟩ | a)
        · rw [← b.inj u hq hp e];exact hv
        · split at a
          · exact (a (mem_image_of_mem _ hp)).elim
          · exact a.elim
    · have n : x ∉ b.f u '' (Q ∩ h ⁻¹' B) := fun a => hx (image_mono inter_subset_left a)
      rw [mem_preimage,push,indicator_of_not_mem hx]
      by_cases v : (0:ℝ) ∈ B <;> simp [n,v,hx]
  rw [e,f,image_comp]
  apply MeasurableSet.union (u.images _ ((compact.inter_right (hB.preimage ch)).image b.cont))
  split
  · exact (b.image u).compl
  · exact MeasurableSet.empty

theorem push_int [IsFiniteMeasure μ] {h : Plane → ℝ} (ch : Continuous h) :
    Integrable (b.push u h) μ := by
  obtain ⟨C,k⟩ := compact.exists_bound_of_continuousOn ch.continuousOn
  apply (integrable_const |C|).mono' (b.push_meas u ch).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ b.region u
  · obtain ⟨p,hp,rfl⟩ := hx
    rw [b.push_apply u _ hp]
    exact (k p hp).trans (le_abs_self _)
  rw [push,indicator_of_not_mem hx,norm_zero]
  exact abs_nonneg _
end Patch

end Patches
end
end Klein.Spline.Deck
