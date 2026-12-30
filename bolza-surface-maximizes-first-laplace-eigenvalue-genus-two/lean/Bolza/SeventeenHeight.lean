import SeventeenParam
import SeventeenInverse

/-! # Differentiating the height of an arbitrary local branch

A continuous section passing through y agrees near the center with
the section obtained from the smooth inverse Fermi chart. This follows
from local injectivity of the projection at y. -/
namespace Bolza.Tube.Parametrization
open Set Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]
    {p : S × ℝ → X} {chart : X → ℂ → X} (b : Parametrization p chart)

theorem height (x : X) (y : S × ℝ) (hpy : p y = x) (u : X → S × ℝ)
    (hu : u x = y) (cu : ContinuousAt u x) (hp : ∀ᶠ z in 𝓝 x, p (u z) = z) :
    ContDiffAt ℝ 1 (fun z => (u (chart x z)).2) 0 ∧
    HasFDerivAt (fun z => (u (chart x z)).2)
      ((1/R) • innerSL ℝ (b.normal y)) 0 := by
  obtain ⟨K,hK,m⟩ := b.scale y
  obtain ⟨f,zero,hf,inv⟩ := smooth_inverse (b.g y) (b.smooth y) (b.zero y) hK m
  let w : ℂ → S × ℝ := fun z => (b.a (b.r y.1 + (f z).re), y.2 + (f z).im)
  have tw : Tendsto w (𝓝 0) (𝓝 y) := by
    have cw : ContinuousAt w 0 :=
      (b.axisLocal.continuous.continuousAt.comp
        (continuousAt_const.add (Complex.continuous_re.continuousAt.comp hf.continuousAt))).prodMk
        (continuousAt_const.add (Complex.continuous_im.continuousAt.comp hf.continuousAt))
    have eq : w 0 = y := by simp [w,zero,b.section_eq]
    exact eq ▸ cw.tendsto
  have tf : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [zero] using hf.continuousAt.tendsto
  have tc : Tendsto (chart x) (𝓝 0) (𝓝 x) := by
    simpa only [b.center] using (b.cont x).tendsto
  have tu : Tendsto (u ∘ chart x) (𝓝 0) (𝓝 y) := by
    simpa only [hu] using cu.tendsto.comp tc
  obtain ⟨W,hW,hy,inj⟩ := b.proj.isLocallyInjective y
  have hmem := hW.mem_nhds hy
  have eq : (fun z => (u (chart x z)).2) =ᶠ[𝓝 (0:ℂ)] fun z => y.2 + (f z).im := by
    filter_upwards [tu.eventually (eventually_mem_set.mpr hmem),
      tw.eventually (eventually_mem_set.mpr hmem), tc.eventually hp,
      tf.eventually (b.rep y), inv] with z hz hz' e r v
    apply congrArg Prod.snd (show u (chart x z) = w z from inj hz hz' ?_)
    dsimp only [Function.comp_apply,w]
    rw [e, r, hpy, v]
  have hs : ContDiffAt ℝ 1 (fun z => y.2 + (f z).im) 0 :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp 0 hf)
  have hd := height_deriv (b.smooth y) hf (b.zero y) zero inv m y.2
  exact ⟨hs.congr_of_eventuallyEq eq, hd.congr_of_eventuallyEq eq⟩

#print axioms height
end
end Bolza.Tube.Parametrization
