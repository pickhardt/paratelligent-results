import RDirection

/-! Differentiability of a deck-invariant lift gives continuous derivatives
in the moving frames. The axis paths need no continuity across choices of
representative, since lifted values coincide along each deck orbit. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}

namespace Layout

def LiftRegular (r : Layout a) (z : H) : Prop :=
  ∃ v : ℂ → ComplexTest.V, ContDiffOn ℝ 1 v (ball (0:ℂ) 1) ∧
    (∀ x, a.eval.val z x = v (r.center x)) ∧
    (∀ y t, ‖y‖ < 1 → ‖t‖ < 1 → Related r.cover.deck y t → v y = v t) ∧
    ∀ x (b : Bool), HasDerivAt
      (fun t : ℝ => v (r.site x ((if b then Complex.I * (t : ℂ) else (t : ℂ)) / 2)))
      (if b then a.eval.dy z x else a.eval.dx z x) 0

def axisRay (b : Bool) (t : ℝ) : ℂ := (if b then Complex.I * (t : ℂ) else (t : ℂ)) / 2

theorem axisRay_zero (b : Bool) : axisRay b 0 = 0 := by simp [axisRay]

theorem axisRay_diff (b : Bool) : DifferentiableAt ℝ (axisRay b) 0 := by
  have d : DifferentiableAt ℝ (fun t : ℝ => (t : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt
  cases b
  · exact d.div_const 2
  · exact (d.const_mul Complex.I).div_const 2

theorem axisRay_near (b : Bool) : ∀ᶠ t in 𝓝 (0:ℝ), ‖axisRay b t‖ < 1 :=
  (axisRay_diff b).continuousAt.norm.eventually (gt_mem_nhds (by simp [axisRay_zero]))

variable (r : Layout a)

def axisVelocity (b : Bool) (x : S) : ℂ :=
  direct (a.light x) (_root_.deriv (axisRay b) 0) *
    ((r.frame x).phase * (1 - (‖(r.frame x).origin‖^2:ℝ)))

theorem axisVelocity_cont (b : Bool) : Continuous (r.axisVelocity b) := by
  have h : Continuous (fun x => direct (a.light x) (_root_.deriv (axisRay b) 0)) :=
    (continuous_of_discreteTopology
      (f := fun e => direct e (_root_.deriv (axisRay b) 0))).comp r.light_continuous
  exact h.mul (r.phase_continuous.mul (continuous_const.sub
    (Complex.continuous_ofReal.comp (r.origin_continuous.norm.pow 2))))

theorem axisVelocity_deriv (b : Bool) (x : S) :
    HasDerivAt (r.site x ∘ axisRay b) (r.axisVelocity b x) 0 := by
  let L := (direct (a.light x)).toContinuousLinearEquiv.toContinuousLinearMap
  have j := L.hasFDerivAt.comp_hasDerivAt 0 (axisRay_diff b).hasDerivAt
  have d := ((r.frame x).center_deriv.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 j (by simp [axisRay_zero])
  apply d.congr_of_eventuallyEq
  filter_upwards [axisRay_near b] with t ht
  exact (r.frame_site x ht).symm

#print axioms axisVelocity_cont
#print axioms axisVelocity_deriv
end Layout

namespace Selection
variable {r : Layout a}

theorem regular (s : Selection r) {z : H} (h : r.LiftRegular z) :
    Continuous (a.eval.val z) ∧ Continuous (a.eval.dx z) ∧ Continuous (a.eval.dy z) ∧
    ∀ x (b : Bool), HasDerivAt (a.eval.val z ∘ s.axes x b)
      (if b then a.eval.dy z x else a.eval.dx z x) 0 := by
  obtain ⟨v,cv,eq,inv,frame⟩ := h
  have ins (x : S) : r.center x ∈ ball (0:ℂ) 1 := by
    simpa [mem_ball] using r.center_in x
  have c : Continuous (a.eval.val z) := by
    rw [funext eq]
    exact cv.continuousOn.comp_continuous r.center_cont ins
  have cv' : Continuous (fun x => fderiv ℝ v (r.center x)) :=
    (cv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).comp_continuous r.center_cont ins
  have jet (x : S) (b : Bool) : (if b then a.eval.dy z x else a.eval.dx z x) =
      fderiv ℝ v (r.center x) (r.axisVelocity b x) := by
    have d := (cv.differentiableOn le_rfl (r.center x) (ins x)).differentiableAt
      (isOpen_ball.mem_nhds (ins x))
    exact (frame x b).unique (d.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (r.axisVelocity_deriv b x) (by simp [Layout.axisRay_zero,Layout.center]))
  have dc (b : Bool) : Continuous (fun x => if b then a.eval.dy z x else a.eval.dx z x) := by
    simp only [jet]
    exact cv'.clm_apply (r.axisVelocity_cont b)
  refine ⟨c,dc false,dc true,?_⟩
  intro x b
  apply (frame x b).congr_of_eventuallyEq
  filter_upwards [Layout.axisRay_near b] with t ht
  rw [Function.comp_apply,eq]
  have i := r.center_in (s.axes x b t)
  have j := r.site_in x ht
  exact inv _ _ i j ((r.cover.fibers _ _ i j).mp (s.locate x ht))

#print axioms regular
end Selection

end
end Klein.Stability.Tiles.Triangulation
