import SeventeenParam

/-! # Differentiation along signed normal paths

At each point of the cylinder we use a single lifted Fermi chart.
The vertical derivative in that chart is continuous and agrees by
uniqueness with the scalar product computed in every moving frame.
The local homeomorphism property of the axial quotient transports
continuity from the plane to the cylinder. -/
namespace Bolza.Tube.Parametrization
open Set Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {p : S × ℝ → X} {chart : X → ℂ → X} (b : Parametrization p chart)
    {F : X → ℝ} {G : X → ℂ}

private def around (y : S × ℝ) (z : ℂ) : S × ℝ :=
  (b.a (b.r y.1 + z.re), y.2 + z.im)

private theorem around_zero (y : S × ℝ) : b.around y 0 = y := by
  simp [around, b.section_eq]

private theorem around_cont (y : S × ℝ) (f : S × ℝ → ℝ)
    (h : ContinuousAt (f ∘ b.around y) 0) : ContinuousAt f y := by
  have loc : IsLocalHomeomorph (b.around y) :=
    (cylinder_local b.axisLocal).comp
      (Homeomorph.addLeft (⟨b.r y.1, y.2⟩ : ℂ)).isLocalHomeomorph
  have e := loc.map_nhds_eq 0
  rw [b.around_zero] at e
  rw [ContinuousAt, ← e, tendsto_map'_iff]
  simpa only [ContinuousAt, Function.comp_apply, b.around_zero] using h

private theorem slide (y : S × ℝ) (z : ℂ) (t : ℝ) :
    b.around y (z + vert (b.around y z).2 t) = ((b.around y z).1,t) := by
  simp [around, vert, Complex.smul_re, Complex.smul_im]
  ring

private theorem pull (h : COne chart F G) (y : S × ℝ) :
    ContDiffAt ℝ 1 (fun z => F (p (b.around y z))) 0 ∧
    HasFDerivAt (fun z => F (p (b.around y z)))
      ((innerSL ℝ (G (p y))).comp (fderiv ℝ (b.g y) 0)) 0 := by
  obtain ⟨c,d⟩ := h (p y)
  have e : (fun z => F (p (b.around y z))) =ᶠ[𝓝 (0:ℂ)]
      (fun w => F (chart (p y) w)) ∘ b.g y :=
    (b.rep y).mono fun z hz => congrArg F hz
  rw [← b.zero y] at c d
  exact ⟨(c.comp 0 (b.smooth y)).congr_of_eventuallyEq e,
    (d.comp 0 ((b.smooth y).differentiableAt le_rfl).hasFDerivAt).congr_of_eventuallyEq e⟩

theorem along (h : COne chart F G) (y : S × ℝ) :
    HasDerivAt (fun t => F (p (y.1,t))) (R * ⟪b.normal y, G (p y)⟫_ℝ) y.2 := by
  have d := (b.pull h y).2
  rw [← vert_zero y.2] at d
  have dh := d.comp_hasDerivAt y.2 (vert_deriv y.2 y.2)
  have e (t : ℝ) : b.around y (vert y.2 t) = (y.1,t) := by
    simpa only [b.around_zero, zero_add] using b.slide y 0 t
  simp only [Function.comp_def, e, vert_zero, ContinuousLinearMap.comp_apply, innerSL_apply] at dh
  rw [normal, real_inner_smul_left, ← mul_assoc,
    mul_one_div_cancel (by norm_num [R] : R ≠ 0), one_mul, real_inner_comm]
  exact dh

theorem joint (h : COne chart F G) :
    Continuous (fun y => F (p y)) ∧ Continuous (fun y => ⟪b.normal y, G (p y)⟫_ℝ) := by
  rw [continuous_iff_continuousAt, continuous_iff_continuousAt, ← forall_and]
  intro y
  let f : ℂ → ℝ := fun z => F (p (b.around y z))
  have c : ContDiffAt ℝ 1 f 0 := (b.pull h y).1
  refine ⟨b.around_cont y _ c.continuousAt,b.around_cont y _ ?_⟩
  have eval : Continuous (fun d : ℂ →L[ℝ] ℝ => d Complex.I) :=
    continuous_id'.clm_apply continuous_const
  have cd : ContinuousAt (fun z => fderiv ℝ f z Complex.I) 0 :=
    eval.continuousAt.comp (c.fderiv_right (m := 0) (by simp)).continuousAt
  apply (cd.div_const R).congr
  filter_upwards [c.eventually (by simp)] with z cz
  let w := b.around y z
  have dz : HasDerivAt (fun t => z + vert w.2 t) Complex.I w.2 :=
    (vert_deriv w.2 w.2).const_add z
  have df : HasFDerivAt f (fderiv ℝ f z) (z + vert w.2 w.2) := by
    rw [vert_zero, add_zero]
    exact (cz.differentiableAt le_rfl).hasFDerivAt
  have dc := df.comp_hasDerivAt w.2 dz
  have e : f ∘ (fun t => z + vert w.2 t) = fun t => F (p (w.1,t)) := by
    funext t
    exact congrArg (F ∘ p) (b.slide y z t)
  rw [e] at dc
  dsimp only [Function.comp_apply]
  rw [dc.unique (b.along h w), mul_div_cancel_left₀ _ (by norm_num [R] : R ≠ 0)]

#print axioms along
#print axioms joint
end
end Bolza.Tube.Parametrization
