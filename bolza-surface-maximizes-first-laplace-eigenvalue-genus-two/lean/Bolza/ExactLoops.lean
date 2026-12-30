import ExactLoopsArc

/-! The integral along every regular loop follows from the ordinary
de Rham law for local primitives. No independent period comparison
in a second marking is needed. -/
namespace Bolza.Geo.Natural
open PC PC.MarkedCycles MeasureTheory PeriodHodge Set Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

namespace Lift

theorem differentiate {q : Quintic} {x y : ℝ → ℂ} (reg : RegularLoop q.f x y)
    {f : ℂ → ℂ} (A : Potentials q f) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    deriv (A.F (arc q x y t) ∘ arc q x y) t = deriv x t * f (x t) / y t := by
  let z : {p : ℂ × ℂ // p.2^2 = q.f p.1} := ⟨(x t,y t),reg.onCurve t ht⟩
  have ha : arc q x y t = some z := (arc_in q x y t ht).trans (q.aff_eq _ z.property)
  have hc : chart q x y t (x t) = some z := (same reg t ht).eq_of_nhds.symm.trans ha
  have ex (w : ℂ) : q.xCoord (chart q x y t w) = w := by
    rw [chart,q.aff_eq _ ((sheet reg t ht).2.2 w)]
    rfl
  obtain ⟨Φ,dΦ,E⟩ := A.regular z (reg.nonzero t ht)
  have e := E _ _ (param reg t ht) hc
  have h : A.F (arc q x y t) ∘ arc q x y =ᶠ[𝓝 t] Φ ∘ x := by
    rw [ha]
    filter_upwards [same reg t ht, (reg.diff t ht).continuousAt.tendsto.eventually e] with s hs he
    rw [Function.comp_apply,hs,Function.comp_apply]
    simpa only [Function.comp_apply,ex] using he
  have d : HasDerivAt Φ (f (x t) / y t) (x t) := dΦ
  rw [h.deriv_eq,(d.comp t (reg.diff t ht).hasDerivAt).deriv,mul_comm,mul_div_assoc]

end Lift

theorem Primitives.integrate {c : IntegralHomology} {paths : ∀ q : Quintic, Paths q}
    (l : Primitives c paths) (p : Quintic) (f : ℂ → ℂ) (hf : p.FirstKind f)
    (x y : ℝ → ℂ) (reg : RegularLoop p.f x y) :
    (∑ k, (c.read p (p.loop x y) k : ℂ) * (paths p).period f k) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv x t * f (x t) / y t := by
  obtain ⟨A,integrate⟩ := l p f hf
  have h : Lift.arc p x y 1 = Lift.arc p x y 0 := by
    rw [Lift.arc_in _ _ _ 1 (by simp),Lift.arc_in _ _ _ 0 (by simp),reg.closedX,reg.closedY]
  have e : p.loop x y = (fun t : unitInterval => Lift.arc p x y t) := by
    funext t
    exact (Lift.arc_in p x y t t.property).symm
  rw [e,← integrate _ (Lift.isArc reg) h]
  exact setIntegral_congr_fun measurableSet_Ioc
    (fun t ht => Lift.differentiate reg A t (Ioc_subset_Icc_self ht))

#print axioms Lift.differentiate
#print axioms Primitives.integrate
end
end Bolza.Geo.Natural
