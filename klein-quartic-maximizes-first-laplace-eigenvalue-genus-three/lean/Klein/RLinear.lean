import RLinQuadratic

/-! A bounded holomorphic function of weight one on the punctured cone
is linear. Multiply by X, then use the two vertices with X = 0 and the
order of contact at [0 : 0 : 1] to divide the conic by X. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets CyclicCover Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000


namespace Conics
variable (F : Triple → ℂ) (s : ConeSection Cone 1 F)
include s in
theorem first_times (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Cone p → ‖F p‖ ≤ C * size p) :
    ∃ c : Fin 6 → ℂ, ∀ p, Cone p → p 0 * F p = ∑ i, c i * productAt p i := by
  obtain ⟨C,cn,h⟩ := b
  refine quadratic_on_cone (fun p => p 0 * F p) ⟨?_,?_⟩ ⟨C,cn,?_⟩
  · intro p hp k hk
    simp only [s.scale _ hp _ hk,Pi.smul_apply,smul_eq_mul]
    ring
  · exact fun f hf e => (hf 0).fun_mul (s.hol f hf e)
  · intro p hp
    rw [norm_mul,sq,mul_left_comm]
    exact mul_le_mul (size_mono p 0) (h p hp) (norm_nonneg _) (pos hp).le

theorem flex_derivative (a : Flex) : HasDerivAt a.x 0 0 := by
  have hx := a.holo.differentiableAt.hasDerivAt
  have hm := hx.mul a.factor_holo.differentiableAt.hasDerivAt
  have hd := hm.unique (((hasDerivAt_id' (0:ℂ)).pow 3).neg.congr_of_eventuallyEq a.cubic)
  have h : _root_.deriv a.x 0 = 0 := by simpa [a.at_zero, Flex.factor] using hd
  rwa [h] at hx

include s in
theorem remove_mixed (c : Fin 6 → ℂ)
    (e : ∀ p, Cone p → p 0 * F p = ∑ i, c i * productAt p i) :
    ∃ d : Triple, ∀ p, Cone p → p 0 * (F p - ∑ i, d i * p i) = 0 := by
  have a1 : c 1 = 0 := by
    have eq := e ![0,1,0] ⟨by intro h;simpa using congrFun h 1,by simp [klein]⟩
    simpa [Fin.sum_univ_succ,productAt,mono] using eq.symm
  have a2 : c 2 = 0 := by
    have eq := e ![0,0,1] ⟨by intro h;simpa using congrFun h 2,by simp [klein]⟩
    simpa [Fin.sum_univ_succ,productAt,mono] using eq.symm
  let d : Triple := ![c 0,c 3,c 5]
  let L : Triple → ℂ := fun p => ∑ i, d i * p i
  have h (p : Triple) (hp : Cone p) :
      p 0 * (F p - L p) = c 4 * (p 1 * p 2) := by
    rw [mul_sub,e p hp]
    simp [L,d,Fin.sum_univ_succ,productAt,mono,a1,a2]
    ring
  obtain ⟨a⟩ := flex_exists
  have arc : ∀ᶠ t in 𝓝 (0:ℂ), Cone (a.P t) := by
    filter_upwards [a.local_model] with t ht
    exact ⟨ht.1.ne,ht.1.curve⟩
  have ana (i : Fin 3) : Hol (fun t => a.P t i) := by
    fin_cases i
    · exact a.holo
    · exact analyticAt_id
    · exact analyticAt_const
  have lin : Hol (fun t => L (a.P t)) :=
    Finset.analyticAt_sum univ fun i _ => analyticAt_const.fun_mul (ana i)
  have diff := ((s.hol a.P ana arc).fun_sub lin).differentiableAt.hasDerivAt
  have e' : (fun t => a.x t * (F (a.P t) - L (a.P t))) =ᶠ[𝓝 (0:ℂ)]
      (fun t => c 4 * t) := by
    filter_upwards [arc] with t ht
    exact (h _ ht).trans (by simp [Flex.P])
  have j := ((flex_derivative a).mul diff).unique
    (((hasDerivAt_id' (0:ℂ)).const_mul (c 4)).congr_of_eventuallyEq e')
  have n : c 4 = 0 := by simpa [a.at_zero] using j.symm
  exact ⟨d,fun p hp => (h p hp).trans (by rw [n,zero_mul])⟩
end Conics

theorem linear_on_cone (F : Triple → ℂ) (s : ConeSection Cone 1 F)
    (b : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, Cone p → ‖F p‖ ≤ C * size p) :
    ∃ c : Triple, ∀ p, Cone p → F p = ∑ i, c i * p i := by
  obtain ⟨c,e⟩ := Conics.first_times F s b
  obtain ⟨d,h⟩ := Conics.remove_mixed F s c e
  let D (p : Triple) := F p - ∑ i, d i * p i
  have sec : ConeSection Cone 2 (fun p => (D p)^2) := by
    constructor
    · intro p hp k hk
      simp only [D,s.scale _ hp _ hk,pow_one,Pi.smul_apply,smul_eq_mul,
        mul_left_comm (d _) k,←mul_sum,←mul_sub,mul_pow]
    · intro f hf cf
      have p : Hol (fun t => ∑ i, d i * f t i) :=
        Finset.analyticAt_sum univ fun i _ => analyticAt_const.fun_mul (hf i)
      exact ((s.hol f hf cf).fun_sub p).fun_pow 2
  have onSheet (u y z : ℂ) (t : Sheet u y z) : D ![1,y,z]^2 = 0 := by
    have q : D ![1,y,z] = 0 := by simpa only [D,Matrix.cons_val_zero,one_mul] using h _ t.lies
    rw [q];norm_num
  refine ⟨d,fun p hp => sub_eq_zero.mp ?_⟩
  exact pow_eq_zero (all_points _ sec onSheet p hp)

#print axioms linear_on_cone
end
end Klein.Stability.Tiles.Triangulation
