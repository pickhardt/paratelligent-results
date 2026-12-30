import EighteenBranchChain

/-! # Normalized finite and infinite branch charts from regular uniformizers -/
namespace Bolza.Projective
open Filter Topology
noncomputable section
set_option maxHeartbeats 2500000

private theorem ramified {S x : ℂ → ℂ} (n : ℂ → ℂ)
    (p : BranchParameter S x) (k : ℂ) (hk : k + k^2/2 = 3/2)
    (ax : ∀ t, t ≠ 0 → AnalyticAt ℂ x t)
    (nx : ∀ t, t ≠ 0 → deriv x t ≠ 0)
    (cx : ∀ t, t ≠ 0 → connection x t = k/t)
    (scale : ∀ t, t ≠ 0 → t^2 * (deriv x t)^2 = n t) :
    ∃ F : ℂ → ℂ, ContinuousAt F 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), n t * S (x t) = 3/2+t^2*F t := by
  obtain ⟨Z,hZ,z₀,E⟩ := p
  refine ⟨schwarz Z, schwarz_cont hZ z₀, ?_⟩
  filter_upwards [E,self_mem_nhdsWithin] with t u ht
  change t ≠ 0 at ht
  obtain ⟨z,az,nz,eq,h⟩ := u
  have e : connection x =ᶠ[𝓝 t] (fun s => k/s) := by
    filter_upwards [eventually_ne_nhds ht] with s hs using cx s hs
  have d := (hasDerivAt_const t k).div (hasDerivAt_id' t) ht
  have principal : t^2 * schwarz x t = -(3/2) := by
    unfold schwarz
    rw [e.deriv_eq.trans d.deriv,cx t ht,← hk]
    field_simp
    ring
  rw [h,← scale t ht,schwarz_change eq az (ax t ht) nz (nx t ht)]
  linear_combination -principal

private def front (a : ℂ) (t : ℂ) := a + t^2
private def back (t : ℂ) := (t^2)⁻¹

private theorem front_d (a t : ℂ) : deriv (front a) t = 2*t := by
  exact ((hasDerivAt_pow 2 t).const_add a).deriv.trans (by norm_num)

private theorem front_c (a t : ℂ) (ht : t ≠ 0) : connection (front a) t = 1/t := by
  have e : deriv (front a) = (fun s : ℂ => 2*s) := funext (front_d a)
  unfold connection
  rw [front_d,e,((hasDerivAt_id' t).const_mul (2:ℂ)).deriv]
  field_simp

private theorem back_d (t : ℂ) (ht : t ≠ 0) : deriv back t = -2/t^3 := by
  have d := (hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)
  unfold back
  rw [d.deriv]
  norm_num
  field_simp
  ring

private theorem back_c (t : ℂ) (ht : t ≠ 0) : connection back t = -3/t := by
  have e : deriv back =ᶠ[𝓝 t] (fun s : ℂ => -2/s^3) := by
    filter_upwards [eventually_ne_nhds ht] with s hs using back_d s hs
  have d := (hasDerivAt_const t (-2:ℂ)).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht)
  unfold connection
  rw [e.deriv_eq.trans d.deriv,back_d t ht]
  norm_num
  field_simp
  ring

theorem BranchCharts.of_parameters {S P : ℂ → ℂ}
    (f : ∀ a : ℂ, P a = 0 → BranchParameter S (fun t => a+t^2))
    (g : BranchParameter S (fun t => (t^2)⁻¹)) :
    BranchCharts S P := by
  constructor
  · intro a ha
    apply ramified (x:=front a) (fun t => 4*t^4) (f a ha) 1 (by norm_num)
    · intro t _
      unfold front
      fun_prop
    · intro t ht
      rw [front_d]
      exact mul_ne_zero (by norm_num) ht
    · exact front_c a
    · intro t _
      rw [front_d]
      ring
  · apply ramified (x:=back) (fun t => 4*((t^2)⁻¹)^2) g (-3) (by norm_num)
    · intro t ht
      exact (analyticAt_id.pow 2).inv (pow_ne_zero 2 ht)
    · intro t ht
      rw [back_d t ht]
      exact div_ne_zero (by norm_num) (pow_ne_zero 3 ht)
    · exact back_c
    · intro t ht
      rw [back_d t ht]
      field_simp
      ring

#print axioms BranchCharts.of_parameters
end
end Bolza.Projective
