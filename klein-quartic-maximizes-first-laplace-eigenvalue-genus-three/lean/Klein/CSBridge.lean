import CSPlacement

/-!
# From the metric quotient to the upper variational comparison

Pull smooth tests across the homeomorphism and compare three integrals. The
common factor between Hausdorff area and the area of the changed metric cancels.
Smooth approximation of arbitrary Lipschitz functions is unnecessary for this
direction.
-/
namespace Klein.Hexagonal
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open scoped Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 42000
variable {u : UpperUniformization} {g : ℝ}
  {X : Type} [MetricSpace X] {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

namespace Placement
variable (b : Placement s m w X)

section Borel
variable [MeasurableSpace X] [BorelSpace X]

theorem mass {f : KleinCurve → ℝ} (hf : smooth u f) :
    (∫ y, f y ^ 2 ∂volumeOn u m w) =
      (b.factor : ℝ) * ∫ z, (f ∘ b.e.symm) z ^ 2 ∂μH[2] := by
  obtain ⟨_,h⟩ := b.lip _ hf
  have e := b.integral (q := fun z => (f ∘ b.e.symm) z ^ 2) (h.continuous.pow 2).measurable
  simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using e

theorem mean {f : KleinCurve → ℝ} (hf : smooth u f) :
    (∫ y, f y ∂volumeOn u m w) =
      (b.factor : ℝ) * ∫ z, (f ∘ b.e.symm) z ∂μH[2] := by
  obtain ⟨_,h⟩ := b.lip _ hf
  have e := b.integral (q := f ∘ b.e.symm) h.continuous.measurable
  simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using e

theorem energy {f : KleinCurve → ℝ} (hf : smooth u f) :
    (∫ x, ‖Changed.grad s m w f x‖ ^ 2 ∂frames u m w) =
      (b.factor : ℝ) * ∫ z, slope (f ∘ b.e.symm) z ^ 2 ∂μH[2] := by
  obtain ⟨_,h⟩ := b.lip _ hf
  let q := fun z => slope (f ∘ b.e.symm) z ^ 2
  have mq : Measurable q := (slope_measurable h).pow_const 2
  rw [← b.integral mq,volumeOn,integral_map (f := fun y => q (b.e y)) (cont_place u).aemeasurable
    (mq.comp b.e.continuous.measurable).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [b.normal] with x hx
  obtain ⟨a⟩ := hx
  exact congrArg (fun r : ℝ => r ^ 2) (a.change hf).symm

theorem quotient {f : KleinCurve → ℝ} (hf : smooth u f) :
    (∫ x, ‖Changed.grad s m w f x‖ ^ 2 ∂frames u m w) /
      (∫ y, f y ^ 2 ∂volumeOn u m w) = rayleigh (f ∘ b.e.symm) := by
  rw [b.energy hf,b.mass hf,mul_div_mul_left _ _ b.positive.ne']
  rfl

theorem lift {f : KleinCurve → ℝ} (hf : smooth u f)
    (total : (volumeOn u m w).real univ = 8 * Real.pi)
    (hz : ∫ y, f y ∂volumeOn u m w = 0)
    (hp : 0 < ∫ y, f y ^ 2 ∂volumeOn u m w) :
    Test (f ∘ b.e.symm) := by
  letI : CompactSpace X := b.compact
  letI : IsFiniteMeasure (μH[2] : Measure X) := b.finite total
  obtain ⟨_,k⟩ := b.lip _ hf
  rw [b.mean hf] at hz
  rw [b.mass hf] at hp
  exact of_mean_zero k ((mul_eq_zero.mp hz).resolve_left b.positive.ne')
    (pos_of_mul_pos_right hp b.positive.le)

end Borel

include b in
theorem upper (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1) (hw : smooth u w)
    (total : (volumeOn u m w).real univ = 8 * Real.pi) :
    first X ≤ eigen s m w := by
  borelize X
  obtain ⟨f,hf,hz,hp⟩ := trial s hm sm hw
  unfold eigen firstValue
  refine le_csInf ⟨_,f,hf,hz,hp,rfl⟩ ?_
  rintro _ ⟨F,H,z,p,rfl⟩
  rw [b.quotient H]
  exact (b.lift H total z p).upper

#print axioms upper
end Placement
end
end Klein.Hexagonal
