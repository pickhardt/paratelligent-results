import RCuSmooth

/-! # Pullback of the correction on the transition annulus

The inverse parameter selects the local sheet through the given point.
The identity holds as germs, so differentiation gives the full real
differential of the radial correction.
-/
namespace Bolza.Geo.Pole.Radial
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology InfinityChart Metric
open scoped ContDiff
open private Bolza.Geo.Pole.outer from PCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 16000

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {G : ℂ → ℂ} {g : Diff}
    (C : Radial p q G g)

theorem pull (t : ℂ) (near : ∀ᶠ z in 𝓝 t, q (p z) = z ∧
    affineY p z ^ 2 = P (affineX p z)) (ht : ‖t‖ ∈ Set.Icc C.d.rIn C.d.rOut) (r : Point)
    (xr : abscissa r = affineX p t) (yr : ordinate r = affineY p t) (v : ℂ) :
    C.α r (deriv (affineX p) t * v) =
      deriv (affineX p) t * v * g (abscissa r) (ordinate r) - fderiv ℝ C.H t v := by
  have tn : t ≠ 0 := norm_pos_iff.mp (C.d.rIn_pos.trans_le ht.1)
  obtain ⟨far,a,_,eq,n⟩ := C.far t tn ht.2
  have hr : P (abscissa r) ≠ 0 := by rw [xr,← eq]; exact pow_ne_zero _ n
  have u : (p t).1 ≠ 0 := by
    intro e
    exact n (by simp [affineY,e])
  have X : AnalyticAt ℂ (affineX p) t := analyticAt_const.fun_div (analyticAt_fst.comp a) u
  have Y : AnalyticAt ℂ (affineY p) t :=
    (analyticAt_snd.comp a).fun_div ((analyticAt_fst.comp a).pow 3) (pow_ne_zero _ u)
  have aR : AnalyticAt ℂ (LocalX.root r) (affineX p t) := by
    rw [← xr]; exact LocalX.analytic r hr
  have sum : LocalX.root r (affineX p t) + affineY p t ≠ 0 := by
    rw [← xr,LocalX.root_center r hr,yr,← two_mul]
    exact mul_ne_zero two_ne_zero n
  have same : ∀ᶠ z in 𝓝 t, LocalX.root r (affineX p z) = affineY p z := by
    filter_upwards [((aR.comp X).continuousAt.add Y.continuousAt).eventually_ne sum,
      near] with z s o
    have m : LocalX.root r (affineX p z) ^ 2 = affineY p z ^ 2 :=
      (LocalX.equation r hr _).trans o.2.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (LocalX.root r (affineX p z) + affineY p z) *
      (LocalX.root r (affineX p z) - affineY p z) = 0 by rw [← sq_sub_sq,m,sub_self])).resolve_left s)
  have E : (C.w ∘ LocalX.chart r) ∘ affineX p =ᶠ[𝓝 t] C.H := by
    filter_upwards [same,near,
      X.continuousAt.norm.eventually (lt_mem_nhds far),a.continuousAt.fst.eventually_ne u]
      with z hz kz farz uz
    have big : C.D.rOut < ‖abscissa (LocalX.chart r (affineX p z))‖ := by
      rw [(local_coords r hr _).1]; exact farz
    have backz : back (affineX p z) (affineY p z) = p z := by
      apply Prod.ext
      · simp [back,affineX]
      · simp only [back,affineX,affineY]
        field_simp
    simp only [Function.comp_apply,w,Bolza.Geo.Pole.outer big,lift,
      (local_coords r hr _).1,(local_coords r hr _).2,hz,backz,kz.1]
  have sw : DifferentiableAt ℝ (C.w ∘ LocalX.chart r) (affineX p t) := by
    rw [← xr]
    exact (chart_smooth C.smooth r hr).differentiableAt (by simp)
  have dc := sw.hasFDerivAt.comp t (X.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [α,corrected,← E.fderiv_eq,dc.fderiv]
  congr 1
  change fderiv ℝ (C.w ∘ LocalX.chart r) (abscissa r) (deriv (affineX p) t * v) =
    fderiv ℝ (C.w ∘ LocalX.chart r) (affineX p t) (v * deriv (affineX p) t)
  rw [xr,mul_comm]

#print axioms pull
end
end Bolza.Geo.Pole.Radial
