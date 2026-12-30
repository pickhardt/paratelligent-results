import PContour
import PFiLinear

/-! # The double cover in a punctured parameter disk

The reciprocal map recovers both coordinates, so composing with the
inverse parameter recovers the argument itself. This gives injectivity
of the pair on any sufficiently small annulus, even when neither
coordinate alone separates points there.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve Filter Topology InfinityChart Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ}

theorem param_near (h : LocalParameter p q) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ (affineX p) t ∧ AnalyticAt ℂ (affineY p) t ∧
      affineY p t ^ 2 = P (affineX p t) ∧ affineY p t ≠ 0 ∧
        q (back (affineX p t) (affineY p t)) = t := by
  filter_upwards [h.ordinary,eventually_nhdsWithin_of_eventually_nhds h.left,
    eventually_nhdsWithin_of_eventually_nhds h.analytic.eventually_analyticAt]
    with t ht left an
  have nz : (p t).1 ≠ 0 := by
    intro z
    exact ht.2 (by simp [affineY,z])
  have x : AnalyticAt ℂ (fun u => (p u).1) t := analyticAt_fst.comp an
  have y : AnalyticAt ℂ (fun u => (p u).2) t := analyticAt_snd.comp an
  refine ⟨analyticAt_const.fun_div x nz,y.fun_div (x.pow 3) (pow_ne_zero _ nz),
    ht.1,ht.2,?_⟩
  have back_eq : back (affineX p t) (affineY p t) = p t := by
    apply Prod.ext
    · simp [back,affineX]
    · simp only [back,affineX,affineY]
      field_simp
  rw [back_eq,left]

theorem param_injective {S : Set ℂ}
    (left : ∀ t ∈ S, q (back (affineX p t) (affineY p t)) = t) :
    Set.InjOn (fun t => (affineX p t,affineY p t)) S := by
  intro t ht u hu e
  exact (left t ht).symm.trans ((congrArg (fun x : ℂ × ℂ => q (back x.1 x.2)) e).trans
    (left u hu))

#print axioms param_near
#print axioms param_injective
end
end Bolza.Geo.Pole
