import WActionRead
import ProjLawJet
import ProjMeas

/-! # Measurability of the generator phase

Follow one small real displacement in the source chart and apply the
generator. Divide its readout by that of the same real displacement in
the target chart. The chart-dependent rotation cancels. For each base
point the ratio eventually equals the complex coordinate of the image
of the unit vector. -/
namespace Bolza.Quasi.Surface.MirrorGerm
open MeasureTheory Filter Topology Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} {p : X → ℂ → X} {a : Frame μ}
    (b : MirrorGerm p a) (c : Tube.Centered p)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

include c m in
theorem axis_measurable (i : Fin 3) : Measurable (fun x => b.A i x 1) := by
  classical
  obtain ⟨D,md,read⟩ := c.read_displacement
  let f := a.g i
  let R (t : ℝ) (x : X) :=
    D (f x,f (p x ((t:ℂ)/2))) / D (f x,p (f x) ((t:ℂ)/2))
  have lim : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have half : Tendsto (fun t : ℝ => (t:ℂ)/2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using lim.div_const (2:ℂ)
  have mr : ∀ᶠ t in 𝓝[≠] (0:ℝ), Measurable (R t) := by
    filter_upwards [half.eventually m] with t mt
    exact (md.comp (f.measurable.prodMk (f.measurable.comp mt))).div
      (md.comp (f.measurable.prodMk (mt.comp f.measurable)))
  let S (t : ℝ) := if Measurable (R t) then R t else fun _ => (0 : ℂ)
  have ms (t : ℝ) : Measurable (S t) := by
    unfold S
    split
    · assumption
    · exact measurable_const
  apply measurable_of_tendsto_metrizable' (𝓝[≠] (0:ℝ)) ms
  refine Tendsto.congr' (f₁ := R) ?_ ?_
  · filter_upwards [mr] with t mt
    exact (if_pos mt).symm
  rw [tendsto_pi_nhds]
  intro x
  obtain ⟨s,ns,h⟩ := read (f x)
  have scaled : Tendsto (fun t : ℝ => b.A i x (t:ℂ)/2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((b.A i x).continuous.tendsto 0).comp lim).div_const (2:ℂ)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [lim.eventually (b.germ i x),half.eventually h,scaled.eventually h,
      self_mem_nhdsWithin] with t ht hu hv n
  have nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n
  change f (p x ((t:ℂ)/2)) = p (f x) (b.A i x (t:ℂ)/2) at ht
  have ax : b.A i x (t:ℂ) = b.A i x 1 * (t:ℂ) := by
    rw [b.orient]
    simp [Complex.star_def]
  dsimp only [R]
  rw [ht,hu,hv,ax,eq_div_iff (mul_ne_zero ns (div_ne_zero nz (by norm_num)))]
  ring

include c m in
theorem weight_measurable (i : Fin 3) :
    AEStronglyMeasurable (fun x => star (b.phase i x)^2) μ := by
  simp only [phase,star_star]
  exact ((b.axis_measurable c m i).pow_const 2).aestronglyMeasurable

#print axioms axis_measurable
#print axioms weight_measurable
end
end Bolza.Quasi.Surface.MirrorGerm
