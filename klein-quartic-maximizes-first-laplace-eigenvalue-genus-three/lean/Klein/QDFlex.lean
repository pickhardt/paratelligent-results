import QRFlex
import QDInverse

/-! The two coordinate flexes share the same local parametrization.
Writing x = t³(z − 1) reduces the equation to an inverse problem
for z/(1 − z)³ at the origin. -/
namespace Klein.Stability.Tiles.Triangulation
open Filter Topology
noncomputable section
set_option Elab.async false

theorem flex_exists : Nonempty Flex := by
  let g : ℂ → ℂ := fun z => z / (1-z)^3
  have h : Jets.Hol g :=
    analyticAt_id.fun_div ((analyticAt_const.fun_sub analyticAt_id).fun_pow 3) (by norm_num)
  have d : HasDerivAt g (1:ℂ) 0 := by
    have i := hasDerivAt_id' (0:ℂ)
    simpa using i.div (((hasDerivAt_const (0:ℂ) (1:ℂ)).sub i).pow 3) (by norm_num)
  obtain ⟨z,hz,z0,e⟩ := ArcLift.solve h (analyticAt_id.fun_pow 7) (by simp [g])
    (by rw [d.deriv]; norm_num)
  refine ⟨⟨fun t => t^3 * (z t - 1),
    (analyticAt_id.fun_pow 3).fun_mul (hz.fun_sub analyticAt_const),?_⟩⟩
  have n : ∀ᶠ t in 𝓝 (0:ℂ), 1 - z t ≠ 0 :=
    (continuousAt_const.sub hz.continuousAt).eventually_ne (by simp [z0])
  filter_upwards [e,n] with t ht hn
  have eq : z t = t^7 * (1-z t)^3 := (div_eq_iff (pow_ne_zero 3 hn)).mp ht
  linear_combination t^3 * eq

#print axioms flex_exists
end
end Klein.Stability.Tiles.Triangulation
