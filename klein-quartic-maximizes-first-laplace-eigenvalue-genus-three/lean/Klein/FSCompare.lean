import FSLocal

/-! Area law on compact subsets of a sufficiently small piece of a face.

For fixed x use its coframe throughout one disk. There are three
distortion bounds. The weight on the face and the hyperbolic weight
on the reference disk each cost a factor k. The Hausdorff measure
estimate costs k². The constant Jacobian 4 J(x) cancels exactly. -/
namespace Klein.Hexagonal.Stretch
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open scoped ComplexConjugate Topology
variable {u : UpperUniformization} {g : ℝ} {X : Type} [MetricSpace X]
  {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable [MeasurableSpace X] [BorelSpace X]

theorem compare_local {e : KleinCurve ≃ₜ X} (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
    (hw : smooth u w) {r : ℝ≥0} (hr : (volume : Measure ℂ) = r • (μH[2] : Measure ℂ))
    (x : Faces) (tan : Tangent (adapt s w sm e x)) {k : ℝ≥0} (l : 1 < (k : ℝ)) :
    ∃ U ∈ 𝓝 x, ∀ K ⊆ U, IsCompact K →
      Within ((k:ℝ≥0∞)^4) (Measure.map e (volumeOn u m w) ((e ∘ u.placeMap) '' K))
        ((r • μH[2] : Measure X) ((e ∘ u.placeMap) '' K)) := by
  let J := fun y => Coframe.area (Real.exp (w (u.placeMap y))) (m y)
  have cJ : Continuous J := by
    simp only [J,Coframe.area_eq]
    exact (((read_continuous hw).comp (cont_place u)).rexp.pow 2).mul
      (continuous_const.sub (hm.norm.pow 2))
  have pJ : 0 < J x := by
    rw [show J x = _ from Coframe.area_eq _ _]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (by nlinarith only [sm x,norm_nonneg (m x)])
  let q := fun z : ℂ => (4:ℝ) / (1 - ‖z‖ ^ 2) ^ 2
  have cq : ContinuousAt q 0 := continuousAt_const.div
    ((continuousAt_const.sub (continuousAt_id.norm.pow 2)).pow 2) (by simp)
  have pq : 0 < q 0 := by norm_num [q]
  obtain ⟨R,mR,hR⟩ := density μ cJ.continuousAt pJ l
  obtain ⟨D,mD,hD⟩ := density volume cq pq l
  obtain ⟨V,mV,hV⟩ := distortion hr tan l
  let L := normalize (Real.exp_pos (w (u.placeMap x))) (sm x)
  have Lv : L ⁻¹' V ∈ 𝓝 (0:ℂ) :=
    L.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨U,mU,hU⟩ := small_lift s x (inter_mem mD Lv)
  refine ⟨R ∩ U,inter_mem mR mU,?_⟩
  intro K sub cp
  obtain ⟨A,ha,ca,im,vol⟩ := hU K (sub.trans inter_subset_right) cp
  have one : Within (k:ℝ≥0∞)
      (Measure.map e (volumeOn u m w) ((e ∘ u.placeMap) '' K)) (ENNReal.ofReal (J x) * μ K) := by
    rw [compact_mass u m w e cp,frames,rescaledArea,withDensity_apply _ cp.measurableSet]
    exact hR K (sub.trans inter_subset_left) cp.measurableSet
  have det : volume (L '' A) = ENNReal.ofReal (J x) * (ENNReal.ofReal (q 0) * volume A) := by
    change volume (linearFrame (Real.exp (w (u.placeMap x))) (m x) '' A) = _
    rw [Measure.addHaar_image_linearMap,linearFrame_det,abs_of_pos (mul_pos (by norm_num) pJ),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),show q 0 = 4 by norm_num [q]]
    unfold J
    ac_rfl
  have two : Within (k:ℝ≥0∞) (ENNReal.ofReal (J x) * μ K) (volume (L '' A)) := by
    rw [det,vol]
    exact (hD A (ha.trans inter_subset_left) ca.measurableSet).scale _
  have E : adapt s w sm e x '' (L '' A) = (e ∘ u.placeMap) '' K := by
    have z : adapt s w sm e x ∘ L = e ∘ point s x := by
      funext y
      change e (point s x (L.symm (L y))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [← image_comp,z,image_comp,im,image_comp]
  have three := hV (L '' A) (image_subset_iff.mpr (ha.trans inter_subset_right))
  rw [E] at three
  rw [show (k:ℝ≥0∞)^4 = k * k * (k:ℝ≥0∞)^2 by ring]
  exact (one.trans two).trans three

#print axioms compare_local
end
end Klein.Hexagonal.Stretch
