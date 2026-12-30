import GeoProperChart
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The relative Jacobian criterion for both charts. At a branch
point use the derivative of the polynomial. Away from the branch
locus use the derivative with respect to the square-root coordinate. -/
namespace Bolza.PC.Parameters
open Filter Topology
noncomputable section
set_option maxHeartbeats 1400000
variable (a : Parameters)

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

theorem reciprocalFamily_regular (z u : ℂ) (hz : ‖z‖ ≤ 2)
    (he : a.reciprocalFamily z u = 0) : deriv (a.reciprocalFamily z) u ≠ 0 := by
  by_cases hu : u = 0
  · simp [hu,a.reciprocalFamily_deriv]
  rw [a.reciprocalFamily_eq z u hu] at he
  have er := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 6 hu)
  rw [a.reciprocalFamily_transfer z u hu,er,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hu) (a.regular z u⁻¹ hz er))

def RelativeRegular (p : ℂ → ℂ) : Prop :=
  ∀ x y : ℂ, y^2 = p x → deriv p x ≠ 0 ∨ 2*y ≠ 0

theorem relativeRegular_of_simple {p : ℂ → ℂ} (h : ∀ x, p x = 0 → deriv p x ≠ 0) :
    RelativeRegular p := by
  intro x y hy
  by_cases e : y = 0
  · exact Or.inl (h x (by simpa [e] using hy.symm))
  · exact Or.inr (mul_ne_zero (by norm_num) e)

theorem jacobian (z : ℂ) (hz : ‖z‖ ≤ 2) :
    RelativeRegular (a.poly z) ∧ RelativeRegular (a.reciprocalFamily z) :=
  ⟨relativeRegular_of_simple (fun x => a.regular z x hz),
   relativeRegular_of_simple (fun u => a.reciprocalFamily_regular z u hz)⟩

/-- Surjectivity of the two-row Jacobian of (parameter, equation).
The parameter derivative of the right side can take any value. -/
theorem RelativeRegular.surjective {p : ℂ → ℂ} (h : RelativeRegular p)
    (x y : ℂ) (e : y^2 = p x) (q : ℂ) :
    Function.Surjective (fun t : ℂ × ℂ × ℂ =>
      (t.1, 2*y*t.2.2 - deriv p x*t.2.1 - q*t.1)) := by
  rintro ⟨r,s⟩
  rcases h x y e with dx|dy
  · refine ⟨(r,-(s + q*r) / deriv p x,0),Prod.ext rfl ?_⟩
    dsimp
    rw [mul_div_cancel₀ _ dx]
    ring
  · refine ⟨(r,0,(s + q*r)/(2*y)),Prod.ext rfl ?_⟩
    dsimp
    rw [mul_div_cancel₀ _ dy]
    ring

def equationMap (p : ℂ → ℂ → ℂ) (q : ℂ × ℂ × ℂ) : ℂ × ℂ :=
  (q.1,q.2.2^2 - p q.1 q.2.1)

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

#print axioms jacobian
#print axioms RelativeRegular.surjective
#print axioms smooth_charts
end
end Bolza.PC.Parameters
