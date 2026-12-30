import RDevelop
import RChDescend

/-! # Increments of a disk primitive

A side pairing fixes the projected abscissa. The chain rule gives
the same differential equation for the translated primitive.
-/
namespace Bolza.Geo.UniformDisk.Pulls
open Quintic PeriodSym.Curve GeoProducts Filter Topology Metric Quasi.Mirrors.Oct
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 18000
variable {b : UniformDisk base} {x : base.Curve}
  {α β : TangentForm} {F G : ℂ → ℂ}

theorem add (f : b.Pulls x α F) (g : b.Pulls x β G) : b.Pulls x (α + β) (F + G) where
  smooth _ ht := (f.smooth _ ht).add (g.smooth _ ht)
  read t ht reg v := by
    change fderiv ℝ (fun u => F u + G u) t v = _
    rw [fderiv_add (f.smooth t ht |>.differentiableAt (by simp))
      (g.smooth t ht |>.differentiableAt (by simp)), ContinuousLinearMap.add_apply,
      f.read t ht reg, g.read t ht reg]
    rfl

theorem scale (f : b.Pulls x α F) (c : ℂ) : b.Pulls x (c • α) (c • F) where
  smooth _ ht := (f.smooth _ ht).const_smul c
  read t ht reg v := by
    change fderiv ℝ (fun u => c • F u) t v = _
    rw [fderiv_const_smul (f.smooth t ht |>.differentiableAt (by simp)),
      ContinuousLinearMap.smul_apply, f.read t ht reg]
    rfl

theorem local_diff (f : b.Pulls x α F) (g : b.Pulls x α G)
    (o : Crossing.OrdinaryProjection base b.cover) (t : ℂ) (ht : t ∈ ball (0:ℂ) 1) :
    ∀ᶠ z in 𝓝 t, F z - G z = F t - G t := by
  have eq : ∀ᶠ z in 𝓝[≠] t, fderiv ℝ F z = fderiv ℝ G z := by
    filter_upwards [b.ordinary_near o x ht,
      eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.mem_nhds ht)] with z h hz
    exact ContinuousLinearMap.ext fun v => (f.read z hz h.1 v).trans (g.read z hz h.1 v).symm
  obtain ⟨a,ha⟩ := fderiv_match ((f.smooth t ht).of_le (by simp))
    ((g.smooth t ht).of_le (by simp)) eq
  filter_upwards [ha] with z hz
  rw [hz,ha.self_of_nhds]
  abel

theorem precompose (f : b.Pulls x α F) (o : Crossing.OrdinaryProjection base b.cover)
    (s : Presentation (b.cover x)) (j : Fin 8) : b.Pulls x α (F ∘ pairing j) where
  smooth t ht := (f.smooth _ (pairing_mem j ht)).comp t
    ((pairing_analytic j ht).restrictScalars (𝕜:=ℝ)).contDiffAt
  read t ht reg v := by
    have eq : b.atPoint x (pairing j t) = b.atPoint x t :=
      congrArg basePoint (pairing_fiber s j ht)
    have reg' : P (b.projX x (pairing j t)) ≠ 0 := by unfold projX; rw [eq]; exact reg
    have e : (b.projX x ∘ pairing j) =ᶠ[𝓝 t] b.projX x := by
      filter_upwards [isOpen_ball.mem_nhds ht] with z hz
      exact congrArg (fun p => abscissa (basePoint p)) (pairing_fiber s j hz)
    have pt := pairing_mem j ht
    have d := (pairing_analytic j ht).differentiableAt
    have df := f.smooth (pairing j t) pt |>.differentiableAt (by simp)
    have ha : DifferentiableAt ℂ (b.projX x) (pairing j t) :=
      (b.analytic_at_ordinary o x pt reg').differentiableAt
    have k := e.deriv_eq
    rw [deriv_comp t ha d] at k
    rw [fderiv_comp t df (d.restrictScalars ℝ),ContinuousLinearMap.comp_apply,
      (d.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      f.read _ pt reg',eq]
    change α _ (deriv (b.projX x) (pairing j t) * (v * deriv (pairing j) t)) = _
    rw [← k]
    congr 1
    ring

#print axioms add
#print axioms scale
#print axioms local_diff
#print axioms precompose
end
end Bolza.Geo.UniformDisk.Pulls
