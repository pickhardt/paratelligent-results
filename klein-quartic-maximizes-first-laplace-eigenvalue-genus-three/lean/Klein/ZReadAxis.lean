import XLiftPDE

/-! # Actual derivatives on the two half-speed rays -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Hurwitz DeckFrame _root_.Metric
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
variable {u : UpperUniformization} {g : ℝ}

open private ray_derivative from VRecenter

theorem read_axis {v : ℂ → ℝ} (d : DifferentiableAt ℝ v 0) (b : Bool) :
    _root_.deriv (v ∘ Layout.axisRay b) 0 = fderiv ℝ v 0 (Jet.direction b) / 2 := by
  have h := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray_derivative b)
    (Layout.axisRay_zero b).symm
  rw [h.deriv,show Jet.direction b / 2 = (1/2:ℝ) • Jet.direction b by
    rw [Complex.real_smul]; push_cast; ring,map_smul,smul_eq_mul]
  ring

theorem read_continuous {F : KleinCurve → ℝ}
    (d : ContDiffOn ℝ 2 (diskRead u F) (ball 0 1)) : Continuous F := by
  obtain ⟨H,t⟩ := u.disk
  have a : Continuous (F ∘ H) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous ((F ∘ H) ∘ Quotient.mk orbits)
    have e : (F ∘ H) ∘ Quotient.mk orbits = fun z : UnitDisk => diskRead u F z.val := by
      funext z
      simp only [Function.comp_apply,t,diskRead]
    rw [e]
    exact d.continuousOn.comp_continuous continuous_subtype_val
      (fun z => mem_ball_zero_iff.mpr z.property)
  simpa [Function.comp_def] using a.comp H.symm.continuous

theorem read_axis_cont (s : ScalarInputs u g) {F : KleinCurve → ℝ}
    (d : ContDiffOn ℝ 2 (diskRead u F) (ball 0 1)) (b : Bool) :
    Continuous (fun x : Faces => _root_.deriv (diskRead u F ∘
      ((s.analysis.realized u).tiling.chambers.layout.site x ∘ Layout.axisRay b)) 0) := by
  let r := (s.analysis.realized u).tiling.chambers.layout
  have ins (x : Faces) : r.center x ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (r.center_in x)
  have cv : Continuous (fun x => fderiv ℝ (diskRead u F) (r.center x)) :=
    (d.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous r.center_cont ins
  have eq (x : Faces) :
      _root_.deriv (diskRead u F ∘ (r.site x ∘ Layout.axisRay b)) 0 =
      fderiv ℝ (diskRead u F) (r.center x) (r.axisVelocity b x) := by
    have h := (d.contDiffAt (isOpen_ball.mem_nhds (ins x))).differentiableAt (by norm_num)
    exact (h.hasFDerivAt.comp_hasDerivAt_of_eq
      0 (r.axisVelocity_deriv b x) (by simp [Layout.axisRay_zero,Layout.center])).deriv
  change Continuous (fun x => _root_.deriv (diskRead u F ∘ (r.site x ∘ Layout.axisRay b)) 0)
  simp_rw [eq]
  exact cv.clm_apply (r.axisVelocity_cont b)

#print axioms read_axis_cont
#print axioms read_axis
#print axioms read_continuous
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
