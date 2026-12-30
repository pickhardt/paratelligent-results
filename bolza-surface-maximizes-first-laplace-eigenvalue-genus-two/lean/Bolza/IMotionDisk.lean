import GeoProperSubmersion
import FourteenWideRegular

/-! # Submersion on the larger coefficient box

The narrow transport estimates cannot be used on this disk. Work
directly with the wide quintic on a parameter disk of radius 6/5.
At the point at infinity the reciprocal equation has derivative
one. Elsewhere its simplicity follows from inversion.
-/
namespace Bolza.PC.Wide.Parameters
open Filter Topology
open Bolza.PC.Parameters (RelativeRegular equationMap relativeRegular_of_simple
  submersive_of_relative Submersive)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option Elab.async false
variable (a : Parameters)

def reciprocalFamily (z u : ℂ) :=
  u - u^5 + z*(a.b*u^3 + (a.c*u^4 + a.e*u^6))

theorem reciprocalFamily_eq (z u : ℂ) (hu : u ≠ 0) :
    a.reciprocalFamily z u = u^6 * a.poly z u⁻¹ := by
  unfold reciprocalFamily poly
  field_simp
  ring

theorem to_reciprocal (z x y : ℂ) (hx : x ≠ 0) (e : y^2 = a.poly z x) :
    (y/x^3)^2 = a.reciprocalFamily z x⁻¹ := by
  rw [a.reciprocalFamily_eq z _ (inv_ne_zero hx),inv_inv,div_pow,e]
  field_simp
  left; ring

theorem from_reciprocal (z u v : ℂ) (hu : u ≠ 0) (e : v^2 = a.reciprocalFamily z u) :
    (v/u^3)^2 = a.poly z u⁻¹ := by
  rw [div_pow,e,a.reciprocalFamily_eq z u hu]
  field_simp
  ring

theorem reciprocalFamily_deriv (z u : ℂ) :
    deriv (a.reciprocalFamily z) u =
      1 - 5*u^4 + z*(3*a.b*u^2 + (4*a.c*u^3 + 6*a.e*u^5)) := by
  have h := (((hasDerivAt_id' u).sub (hasDerivAt_pow 5 u)).add
    ((((hasDerivAt_pow 3 u).const_mul a.b).add
      (((hasDerivAt_pow 4 u).const_mul a.c).add
        ((hasDerivAt_pow 6 u).const_mul a.e))).const_mul z))
  unfold reciprocalFamily
  rw [h.deriv]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  ring

theorem reciprocalFamily_transfer (z u : ℂ) (hu : u ≠ 0) :
    deriv (a.reciprocalFamily z) u =
      6*u^5*a.poly z u⁻¹ - u^4*deriv (a.poly z) u⁻¹ := by
  have hp : DifferentiableAt ℂ (a.poly z) u⁻¹ := by unfold poly; fun_prop
  have hc := hp.hasDerivAt.comp (h := fun t : ℂ => t⁻¹) u (hasDerivAt_inv hu)
  have hd := (hasDerivAt_pow 6 u).mul hc
  have e := hd.congr_of_eventuallyEq (f₁ := a.reciprocalFamily z)
    ((eventually_ne_nhds hu).mono (fun v hv => a.reciprocalFamily_eq z v hv))
  rw [e.deriv]
  simp only [Function.comp_apply]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub]
  rw [show u ^ 6 * (deriv (a.poly z) u⁻¹ * -(u^2)⁻¹) = -(u^4*deriv (a.poly z) u⁻¹) by
    generalize deriv (a.poly z) u⁻¹ = c
    field_simp
    ring]
  ring

theorem reciprocalFamily_regular (z u : ℂ) (hz : ‖z‖ ≤ 1.2)
    (he : a.reciprocalFamily z u = 0) : deriv (a.reciprocalFamily z) u ≠ 0 := by
  by_cases hu : u = 0
  · simp [hu,a.reciprocalFamily_deriv]
  rw [a.reciprocalFamily_eq z u hu] at he
  have er := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 6 hu)
  rw [a.reciprocalFamily_transfer z u hu,er,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hu) (a.regular z u⁻¹ hz er))

theorem jacobian (z : ℂ) (hz : ‖z‖ ≤ 1.2) :
    RelativeRegular (a.poly z) ∧ RelativeRegular (a.reciprocalFamily z) :=
  ⟨relativeRegular_of_simple (fun x => a.regular z x hz),
   relativeRegular_of_simple (fun u => a.reciprocalFamily_regular z u hz)⟩

theorem smooth_charts :
    ContDiff ℂ ⊤ (equationMap a.poly) ∧ ContDiff ℂ ⊤ (equationMap a.reciprocalFamily) := by
  have z : ContDiff ℂ ⊤ (fun q : ℂ × ℂ × ℂ => q.1) := contDiff_fst
  have x : ContDiff ℂ ⊤ (fun q : ℂ × ℂ × ℂ => q.2.1) := contDiff_fst.comp contDiff_snd
  have y : ContDiff ℂ ⊤ (fun q : ℂ × ℂ × ℂ => q.2.2) := contDiff_snd.comp contDiff_snd
  have k (t : ℂ) : ContDiff ℂ ⊤ (fun _ : ℂ × ℂ × ℂ => t) := contDiff_const
  constructor
  · exact z.prodMk ((y.pow 2).sub (((x.pow 5).sub x).add
      (z.mul (((k a.b).mul (x.pow 3)).add (((k a.c).mul (x.pow 2)).add (k a.e))))))
  · exact z.prodMk ((y.pow 2).sub ((x.sub (x.pow 5)).add
      (z.mul (((k a.b).mul (x.pow 3)).add
        (((k a.c).mul (x.pow 4)).add ((k a.e).mul (x.pow 6)))))))

theorem submersive (a : Parameters) (z : ℂ) (hz : ‖z‖ ≤ 1.2) :
    Submersive a.poly z ∧ Submersive a.reciprocalFamily z := by
  obtain ⟨f,g⟩ := a.jacobian z hz
  obtain ⟨s,t⟩ := a.smooth_charts
  constructor
  · apply submersive_of_relative f s
    · intro x; unfold poly; fun_prop
    · unfold poly; fun_prop
  · apply submersive_of_relative g t
    · intro x; unfold reciprocalFamily; fun_prop
    · unfold reciprocalFamily; fun_prop

#print axioms submersive
end
end Bolza.PC.Wide.Parameters
