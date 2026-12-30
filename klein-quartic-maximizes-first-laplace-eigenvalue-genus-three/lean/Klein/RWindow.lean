import RSurject
import RPolarSupport

/-! Projective charts on the disk, extended by their center outside it
so that pushforwards can be taken on the whole complex plane. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def window (x : S) (z : ℂ) : KleinCurve :=
  if h : ‖z‖ < 1 then ofCone (r.image x z) (r.cover.disk.valid _ (r.site_in x h))
  else r.proj x

theorem window_in (x : S) {z : ℂ} (hz : ‖z‖ < 1) :
    r.window x z = ofCone (r.image x z) (r.cover.disk.valid _ (r.site_in x hz)) :=
  dif_pos hz

theorem window_continuous (x : S) :
    ContinuousOn (r.window x) (ball 0 1) := by
  let D := ball (0 : ℂ) 1
  have norm (z : D) : ‖(z : ℂ)‖ < 1 := by simpa only [D,mem_ball,dist_zero_right] using z.property
  have site : Continuous (fun z : D => r.site x z) := by
    have u : (fun z : D => r.site x z) =
        fun z : D => (r.frame x).atZ (direct (a.light x) z) :=
      funext fun z => (r.frame_site x (norm z)).symm
    rw [u]
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz : ‖direct (a.light x) z‖ < 1 := by rw [direct_norm];exact norm z
    have ac : ContinuousAt (direct (a.light x)) (z:ℂ) :=
      (direct (a.light x)).toContinuousLinearEquiv.continuous.continuousAt
    exact (((r.frame x).jac hz).continuousAt.comp ac).comp
      (continuous_subtype_val.continuousAt (x:=z))
  apply continuousOn_iff_continuous_restrict.mpr
  have e : D.restrict (r.window x) =
      fun z : D => ofCone (r.image x z) (r.cover.disk.valid _ (r.site_in x (norm z))) :=
    funext fun z => r.window_in x (norm z)
  rw [e]
  exact continuous_ofCone (f:=fun z : D => r.image x z) (fun i =>
    (r.cover.disk.hol i).continuousOn.comp_continuous site
      (fun z => by simpa [mem_ball] using r.site_in x (norm z))) _

theorem window_measurable (x : S) : Measurable (r.window x) := by
  refine measurable_of_restrict_of_restrict_compl (s:=ball (0:ℂ) 1)
    isOpen_ball.measurableSet (continuousOn_iff_continuous_restrict.mp
      (r.window_continuous x)).measurable ?_
  have e : (ball (0:ℂ) 1)ᶜ.restrict (r.window x) =
      fun _ => r.proj x := by
    funext z
    have hz : ¬ ‖(z : ℂ)‖ < 1 := by simpa only [Set.mem_compl_iff,mem_ball,dist_zero_right] using z.property
    exact dif_neg hz
  rw [e]
  exact measurable_const

#print axioms window_continuous
#print axioms window_measurable
end Layout
end
end Klein.Stability.Tiles.Triangulation
