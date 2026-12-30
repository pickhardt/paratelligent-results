import MomentDiff
import SeventeenShift
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination

/-! # The orthonormal component on a recentered disk

The factor of two from the centered coordinate cancels the half in
the Wirtinger derivative. The same rotation works for every scalar.
-/
namespace Bolza.Cert
open Filter Topology Metric Tube
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {z r : ℂ}

private theorem tangent {t : ℝ} {u : ℝ → ℂ} {v : ℂ}
    (hu : HasDerivAt u v t) (e : u t = z) (hz : z ∈ ball (0:ℂ) 1) :
    HasDerivAt (fun s => 2 * shift z r (u s))
      ((2 * r / (1 - star z * z)) * v) t := by
  have h := shift_denom hz hz
  have a := (((hu.sub_const z).div ((hu.const_mul (star z)).const_sub 1)
    (by simpa only [e] using h)).const_mul r).const_mul 2
  simp only [e,sub_self,zero_mul,sub_zero] at a
  convert a using 1
  generalize (1-star z*z) = D at h ⊢
  field_simp
  ring

private theorem direction {t : ℝ} {u : ℝ → ℂ} {v : ℂ}
    {F g : ℂ → ℝ} {V : ℂ} (hf : HasFDerivAt F (innerSL ℝ V) 0)
    (he : g =ᶠ[𝓝 z] fun w => F (2 * shift z r w))
    (hu : HasDerivAt u v t) (e : u t = z) (hz : z ∈ ball (0:ℂ) 1) :
    deriv (fun s => g (u s)) t = ((2 * r / (1 - star z * z) * v) * star V).re := by
  have h := hf.comp_hasDerivAt_of_eq t (tangent (r:=r) hu e hz)
    (by rw [e,shift_zero,mul_zero])
  have ht : Tendsto u (𝓝 t) (𝓝 z) := by rw [← e]; exact hu.continuousAt.tendsto
  exact (h.congr_of_eventuallyEq (he.comp_tendsto ht)).deriv

theorem change_center {F g : ℂ → ℝ} {V : ℂ} (hf : HasFDerivAt F (innerSL ℝ V) 0)
    (he : g =ᶠ[𝓝 z] fun w => F (2 * shift z r w))
    (hz : z ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1) :
    star V = star r * (((1-‖z‖^2:ℝ) : ℂ) * wirtinger g z) := by
  have dx : HasDerivAt (fun x : ℝ => (⟨x,z.im⟩:ℂ)) 1 z.re := by
    have h := ((hasDerivAt_id' z.re).ofReal_comp).add_const ((z.im:ℂ)*Complex.I)
    convert h using 1
    · funext t
      apply Complex.ext <;> simp
  have dy : HasDerivAt (fun y : ℝ => (⟨z.re,y⟩:ℂ)) Complex.I z.im := by
    have h := (((hasDerivAt_id' z.im).ofReal_comp).mul_const Complex.I).const_add (z.re:ℂ)
    convert h using 1
    · funext t
      apply Complex.ext <;> simp
    · simp
  have h : wirtinger g z = (2*r/(1-star z*z))*star V/2 := by
    rw [wirtinger,direction hf he dx rfl hz,direction hf he dy rfl hz,mul_one,
      mul_right_comm _ Complex.I (star V)]
    generalize (2*r/(1-star z*z))*star V = a
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.normSq_apply]
  have denom : ((1-‖z‖^2:ℝ) : ℂ) = 1-star z*z := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm z]
    rfl
  have unit : star r*r = 1 := by
    rw [mul_comm]
    change r * (starRingEnd ℂ) r = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hr,one_pow,Complex.ofReal_one]
  rw [h,denom]
  have hn := shift_denom hz hz
  have cancel (D : ℂ) (ne : D ≠ 0) : D * (2*r/D*star V/2) = r*star V := by
    field_simp
    ring
  rw [cancel _ hn,← mul_assoc,unit,one_mul]

#print axioms change_center
end
end Bolza.Cert
