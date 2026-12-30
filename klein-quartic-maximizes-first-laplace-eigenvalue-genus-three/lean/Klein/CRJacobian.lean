import CRDifferential
import LArea

/-! # Change of center preserves hyperbolic area -/
namespace Klein.Pants.Weave.Paving.Riemann
open Primitive Primitive.Lifted Darts.Project Real Spline.Deck.Patches Spline.Axis MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 32000
variable {l : ℕ → ℝ} {U : Lifted.Cover l} (w : Spline.Deck.Patches.Frame U) (F : Motion)

theorem time_eq {z : Space} (h : upper z) : time z.2 = z.1 := by
  have v := h.1
  unfold lor Lifted.dot at v
  rw [time,show 1 + z.2.1 ^ 2 + z.2.2 ^ 2 = z.1 ^ 2 by linarith only [v]]
  exact sqrt_sq h.2.le

def shift (p : V) := (F.L (w.lift p)).2
def differential (p : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.snd ℝ ℝ V).comp (F.L.toContinuousLinearMap.comp (tangent w p))

theorem deriv_shift (p : V) : HasFDerivAt (shift w F) (differential w F p) p :=
  (F.L.hasFDerivAt.comp p (lift_deriv w p)).snd

theorem cont : Continuous (shift w F) :=
  continuous_iff_continuousAt.mpr fun p => (deriv_shift w F p).continuousAt

theorem high (p : V) : upper (F.L (w.lift p)) :=
  (F.time _).mpr (w.sheet p)

theorem graph (p : V) : (time (shift w F p),shift w F p) = F.L (w.lift p) :=
  Prod.ext (time_eq (high w F p)) rfl

theorem inj : Function.Injective (shift w F) := by
  intro p q e
  have k := graph w F p
  rw [e,graph] at k
  exact w.R.injective (congrArg Prod.snd (F.L.injective k.symm))

theorem det_eq (p : V) :
    (differential w F p).det =
    time (shift w F p) * det3 (w.lift p) (tangent w p (1,0)) (tangent w p (0,1)) := by
  have h (v : V) : lor (F.L (w.lift p)) (F.L (tangent w p v)) = 0 := by
    rw [F.inner,normal]
  rw [Spline.Deck.Patches.det_apply]
  have k := area_form (high w F p) (h (1,0)) (h (0,1))
  rw [F.volume,← time_eq (high w F p)] at k
  change (F.L (tangent w p (1,0))).2.1 * (F.L (tangent w p (0,1))).2.2 -
    (F.L (tangent w p (0,1))).2.1 * (F.L (tangent w p (1,0))).2.2 = _
  rw [mul_comm (F.L (tangent w p (0,1))).2.1]
  exact k.symm

theorem jacobian (p : V) :
    ENNReal.ofReal |(differential w F p).det| * weight (shift w F p) = weight p := by
  have hp : 0 < time p := (w.sheet p).2
  have hq : 0 < time (shift w F p) := by rw [shift,time_eq (high w F p)]; exact (high w F p).2
  unfold weight
  rw [← ENNReal.ofReal_mul (abs_nonneg _),Spline.Deck.density_eq,Spline.Deck.density_eq,
    det_eq,abs_mul,abs_of_pos hq]
  congr 1
  field_simp
  rw [mul_comm]
  exact normalization w p

theorem shift_measure (K : Set V) (c : IsCompact K) :
    Measure.map (shift w F) ((volume.restrict K).withDensity weight) =
      (volume.restrict (shift w F '' K)).withDensity weight := by
  letI : Measure.IsAddHaarMeasure (volume : Measure V) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  have m := (cont w F).measurable
  apply Measure.ext
  intro T ht
  have sm : ∀ p ∈ (shift w F ⁻¹' T ∩ K),
      HasFDerivWithinAt (shift w F) (differential w F p) (shift w F ⁻¹' T ∩ K) p :=
    fun p _ => (deriv_shift w F p).hasFDerivWithinAt
  rw [Measure.map_apply m ht,withDensity_apply _ (m ht),withDensity_apply _ ht,
    Measure.restrict_restrict (m ht),Measure.restrict_restrict ht,← image_preimage_inter,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ((m ht).inter c.measurableSet)
      sm (inj w F).injOn]
  simp only [jacobian]

#print axioms shift_measure
end
end Klein.Pants.Weave.Paving.Riemann
