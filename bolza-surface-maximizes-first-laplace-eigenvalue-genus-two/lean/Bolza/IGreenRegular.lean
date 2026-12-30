import IGreenSpeed

/-! # The derivative defining the central density is nonzero -/
namespace Bolza.Geo.SharedDisk
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing Set
open scoped Classical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000

variable {p : ℂ → Point} {S : Set ℂ}

theorem valid (h : S ∈ 𝓝 (0:ℂ)) (inj : InjOn p S)
    (a : Front p (speed p) 0 ∨ Back p (speed p) 0) :
    DifferentiableAt ℂ (localParam (p 0) ∘ p) 0 ∧ speed p 0 ≠ 0 := by
  rcases a with ⟨u,v,f,g,k⟩ | ⟨u,v,f,g,o,k⟩
  · have e : ∀ᶠ z in 𝓝 (0:ℂ), v z^2 = base.f (u z) := k.mono fun _ q => q.1
    have m : ∀ᶠ z in 𝓝 (0:ℂ), p z = (basePoint ∘ base.aff) (u z,v z) :=
      k.mono fun _ q => q.2.1
    obtain ⟨r,j,w⟩ := k.self_of_nhds
    rw [localParam,j,basePoint_aff _ r,if_neg (Option.some_ne_none _),w]
    change DifferentiableAt ℂ ((if v 0 = 0 then ordinate else abscissa) ∘ p) 0 ∧ _
    by_cases b : v 0 = 0
    · rw [if_pos b,if_pos b]
      have n : base.f (u 0) = 0 := by rw [← e.self_of_nhds,b]; norm_num
      refine ⟨g.differentiableAt.congr_of_eventuallyEq ?_,
        branch_nonzero h inj f g e m (base.analytic_f _) (base.simple _ n)⟩
      filter_upwards [k] with z hz
      rw [Function.comp_apply,hz.2.1,basePoint_aff _ hz.1]
      rfl
    · rw [if_neg b,if_neg b]
      refine ⟨f.differentiableAt.congr_of_eventuallyEq ?_,ordinary_nonzero h inj f g e m b⟩
      filter_upwards [k] with z hz
      rw [Function.comp_apply,hz.2.1,basePoint_aff _ hz.1]
      rfl
  · have e : ∀ᶠ z in 𝓝 (0:ℂ), v z^2 = base.rev (u z) := k.mono fun _ q => q.1
    have m : ∀ᶠ z in 𝓝 (0:ℂ), p z = (basePoint ∘ base.inf) (u z,v z) :=
      k.mono fun _ q => q.2.1
    have n : p 0 = none := by
      rw [k.self_of_nhds.2.1,Quintic.inf,if_pos o,basePoint_none]
    rw [localParam,if_pos n,k.self_of_nhds.2.2,if_pos o]
    refine ⟨g.differentiableAt.congr_of_eventuallyEq ?_,
      branch_nonzero h inj f g e m (base.analytic_rev _)
        (by rw [o,base.rev_deriv]; exact one_ne_zero)⟩
    filter_upwards [k] with z hz
    rw [Function.comp_apply,hz.2.1]
    exact (reciprocal_values hz.1).2.2

#print axioms valid
end
end Bolza.Geo.SharedDisk
