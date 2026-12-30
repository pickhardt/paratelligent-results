import EighteenEntire
import Mathlib.Tactic.FieldSimp

/-! # Clearing the poles of the projective connection

At a finite branch value we use the slope of the defining quintic. At
infinity only its monic leading term contributes. The degree-eight
polynomial and all its interpolation data are conclusions. -/
namespace Bolza.Projective
open Polynomial Filter Bornology
open scoped Topology
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

variable {P S : ℂ → ℂ}

def cleared (P S : ℂ → ℂ) (z : ℂ) : ℂ :=
  if P z = 0 then (3/8:ℂ) * (deriv P z)^2 else P z^2*S z

theorem regular (hp : Differentiable ℂ P) (hs : ∀ z, P z ≠ 0 → DifferentiableAt ℂ S z)
    (z : ℂ) (hz : P z ≠ 0) : DifferentiableAt ℂ (cleared P S) z := by
  apply (((hp z).pow 2).mul (hs z hz)).congr_of_eventuallyEq
  filter_upwards [(hp z).continuousAt.eventually_ne hz] with x hx
  simp [cleared,hx]

theorem branch (hp : Differentiable ℂ P) (hs : ∀ z, P z ≠ 0 → DifferentiableAt ℂ S z)
    (a : ℂ) (ha : P a = 0) (simple : deriv P a ≠ 0)
    (lim : Tendsto (fun z => (z-a)^2*S z) (𝓝[≠] a) (𝓝 (3/8))) :
    DifferentiableAt ℂ (cleared P S) a := by
  have d := hasDerivAt_iff_tendsto_slope.mp (hp a).hasDerivAt
  have nz : ∀ᶠ z in 𝓝[≠] a, P z ≠ 0 := by
    filter_upwards [d.eventually (isOpen_ne.mem_nhds simple)] with z hz
    intro eq
    apply hz
    simp [slope_def_field,eq,ha]
  have hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ (cleared P S) z :=
    nz.mono (fun z h => regular hp hs z h)
  apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd _).differentiableAt
  apply continuousWithinAt_compl_self.mp
  change Tendsto _ _ (𝓝 (cleared P S a))
  rw [show cleared P S a = _ from if_pos ha]
  refine (lim.mul (d.pow 2)).congr' ?_
  filter_upwards [nz,self_mem_nhdsWithin] with z hz ne
  have h : z-a ≠ 0 := sub_ne_zero.mpr ne
  simp only [cleared,hz,if_false,slope_def_field,ha,sub_zero]
  field_simp
  ring

theorem leading (monic : ∃ a b c d e : ℂ, ∀ x, P x = x^5+a*x^4+b*x^3+c*x^2+d*x+e) :
    Tendsto (fun z => P z * z⁻¹^5) (cobounded ℂ) (𝓝 1) := by
  obtain ⟨a,b,c,d,e,h⟩ := monic
  let f := fun x : ℂ => 1+a*x+b*x^2+c*x^3+d*x^4+e*x^5
  have hc : Continuous f := by unfold f; fun_prop
  have eq : f 0 = 1 := by simp [f]
  have k := (hc.tendsto 0).comp (tendsto_inv₀_cobounded (α := ℂ))
  rw [eq] at k
  refine k.congr' ?_
  filter_upwards [far] with z hz
  simp only [Function.comp_apply,h,f]
  have aux (n m : ℕ) : z^n*z⁻¹^(n+m) = z⁻¹^m := by
    rw [pow_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hz,one_pow,one_mul]
  have e₀ : z^5*z⁻¹^5 = 1 := by rw [← mul_pow,mul_inv_cancel₀ hz,one_pow]
  have e₁ : z^4*z⁻¹^5 = z⁻¹ := by simpa using aux 4 1
  have e₂ : z^3*z⁻¹^5 = z⁻¹^2 := aux 3 2
  have e₃ : z^2*z⁻¹^5 = z⁻¹^3 := aux 2 3
  have e₄ : z*z⁻¹^5 = z⁻¹^4 := by simpa using aux 1 4
  simp only [add_mul,mul_assoc,e₀,e₁,e₂,e₃,e₄]

theorem polynomial (hp : Differentiable ℂ P)
    (monic : ∃ a b c d e : ℂ, ∀ x, P x = x^5+a*x^4+b*x^3+c*x^2+d*x+e)
    (simple : ∀ a, P a = 0 → deriv P a ≠ 0)
    (hs : ∀ z, P z ≠ 0 → DifferentiableAt ℂ S z)
    (fin : ∀ a, P a = 0 → Tendsto (fun z => (z-a)^2*S z) (𝓝[≠] a) (𝓝 (3/8)))
    (inf : Tendsto (fun z => z^2*S z) (cobounded ℂ) (𝓝 (3/8))) :
    ∃ T : Polynomial ℂ, T.natDegree ≤ 8 ∧ T.coeff 8 = 3/8 ∧
      (∀ a, P a = 0 → T.eval a = (3/8:ℂ) * (deriv P a)^2) ∧
      ∀ z, P z ≠ 0 → T.eval z = P z^2 * S z := by
  have d : Differentiable ℂ (cleared P S) := by
    intro a
    by_cases h : P a = 0
    · exact branch hp hs a h (simple a h) (fin a h)
    exact regular hp hs a h
  have g := leading monic
  have b := (g.pow 2).mul inf
  rw [one_pow,one_mul] at b
  have h : Tendsto (fun z => cleared P S z * z⁻¹^8) (cobounded ℂ) (𝓝 (3/8)) := by
    refine b.congr' ?_
    filter_upwards [far,g.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1:ℂ) ≠ 0))] with z hz hn
    have nz : P z ≠ 0 := left_ne_zero_of_mul hn
    simp only [cleared,nz,if_false]
    field_simp
    ring
  obtain ⟨T,de,co,eq⟩ := entire 8 d h
  exact ⟨T,de,co,fun a ha => by simp [eq,cleared,ha],fun z hz => by simp [eq,cleared,hz]⟩

#print axioms polynomial
end
end Bolza.Projective
