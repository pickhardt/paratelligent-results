import VFace

/-! Arclength on the 504 paired sides. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas Klein.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

abbrev Sides := Atlas.Bank × ↥Atlas.interval

instance : CompactSpace Atlas.interval := isCompact_iff_compactSpace.mp isCompact_Icc

def dy : Measure Atlas.interval := Measure.comap Subtype.val volume

instance : IsFiniteMeasure dy := by
  constructor
  rw [dy,comap_subtype_coe_apply (show MeasurableSet Atlas.interval from measurableSet_Icc),
    Set.image_univ,Subtype.range_coe]
  exact measure_Icc_lt_top

def sideWeight (p : Sides) : ℝ := Atlas.density p.1.1 p.2

theorem sideWeight_nonneg (p : Sides) : 0 ≤ sideWeight p := by
  unfold sideWeight Atlas.density
  apply div_nonneg (norm_nonneg _)
  linarith only [(Atlas.conformal p.1.1 p.2 (abs_le.mpr p.2.property)).1]

theorem sideWeight_cont : Continuous sideWeight := by
  have h (s : Wall) : Continuous (pt s) := by
    unfold pt
    fin_cases s <;> simp [pt,Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  apply continuous_prod_of_discrete_left.mpr
  intro e
  change Continuous fun t : Atlas.interval => Atlas.density e.1 t
  unfold Atlas.density
  apply Continuous.div continuous_const
  · have z := h e.1
    unfold factor
    fun_prop
  · intro t
    linarith only [(Atlas.conformal e.1 t (abs_le.mpr t.property)).1]

def ν : Measure Sides := (Measure.count.prod dy).withDensity
  (fun p => ENNReal.ofReal (sideWeight p))

instance : IsFiniteMeasure ν := by
  apply isFiniteMeasure_withDensity_ofReal
  exact (sideWeight_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral

#synth BorelSpace Sides
#synth CompactSpace Sides
#synth IsFiniteMeasure ν

theorem arclength (f : Atlas.Bank → ℝ → ℝ) (hf : ∀ e, Continuous (f e)) :
    (∫ p : Sides, f p.1 p.2 ∂ν) =
      ∑ e : Atlas.Bank, ∫ t in Atlas.interval, Atlas.density e.1 t * f e t := by
  have c : Continuous (fun p : Sides => f p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr fun e => (hf e).comp continuous_subtype_val
  have i : Integrable (fun p : Sides => sideWeight p * f p.1 p.2) (Measure.count.prod dy) :=
    (sideWeight_cont.mul c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ν,integral_withDensity_eq_integral_toReal_smul sideWeight_cont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp only [ENNReal.toReal_ofReal (sideWeight_nonneg _),smul_eq_mul]
  rw [integral_prod _ i,integral_count]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact integral_subtype_comap (show MeasurableSet Atlas.interval from measurableSet_Icc)
    (fun t => Atlas.density e.1 t * f e t)

def segments : Atlas.Segments ν where
  coords := Equiv.refl _
  arclength := arclength

#print axioms sideWeight_cont
#print axioms arclength
#print axioms segments
end
end Klein.Stability.Tiles.Triangulation.Standard
