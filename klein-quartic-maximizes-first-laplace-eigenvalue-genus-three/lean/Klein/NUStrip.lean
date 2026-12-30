import NUCollar
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Flat coordinates on the cyclic cover. The disjoint collars use
only the central subinterval of the complete horizontal strip. -/
namespace Klein.Stability
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000

namespace StripField
def strip := {z : ℂ | z.im ∈ Ioo (-(π / 2)) (π / 2)}
def flat (s r : ℝ) := (s:ℂ) + (arctan (sinh r):ℂ) * Complex.I

theorem inside (s r : ℝ) : flat s r ∈ strip := by
  simpa [flat,strip] using arctan_mem_Ioo (sinh r)

theorem opened : IsOpen strip := isOpen_Ioo.preimage Complex.continuous_im

theorem height (r : ℝ) :
    HasDerivAt (fun t => arctan (sinh t)) (1/cosh r) r := by
  convert (hasDerivAt_sinh r).arctan using 1
  rw [show 1 + sinh r ^ 2 = cosh r ^ 2 by linarith only [sinh_sq r]]
  field_simp
  ring

theorem vertical (s r : ℝ) :
    HasDerivAt (flat s) ((1/cosh r : ℝ) * Complex.I) r := by
  have t := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (height r)
  exact (t.mul_const Complex.I).const_add (s:ℂ)

theorem horizontal (s r : ℝ) :
    HasDerivAt (fun t => flat t r) 1 s := by
  have t := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)
  simpa [Function.comp_def,flat] using t.add_const ((arctan (sinh r):ℂ) * Complex.I)

variable {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q strip)

include hq in
theorem along (s r : ℝ) (p : ℝ → ℂ) (x : ℝ) (v : ℂ) (hp : HasDerivAt p v x)
    (e : p x = flat s r) : HasDerivAt (q ∘ p) (deriv q (flat s r) * v) x := by
  rw [← e]
  have d := hq.differentiableAt (opened.mem_nhds (e.symm ▸ inside s r))
  exact d.hasDerivAt.complexToReal_fderiv.comp_hasDerivAt x hp

include hq in
theorem cont : Continuous (fun p : ℝ × ℝ => q (flat p.1 p.2)) :=
  hq.continuousOn.comp_continuous (by have h : Continuous arctan := continuous_arctan; unfold flat; fun_prop) (fun p => inside p.1 p.2)

def profile {L : ℝ} (period : ∀ z ∈ strip, q (z+L) = q z)
    (hol : DifferentiableOn ℂ q strip) : Parallel L where
  u s r := (q (flat s r)).re
  v s r := (q (flat s r)).im
  D s r := -(deriv q (flat s r)).im / cosh r
  cu := Complex.continuous_re.comp (cont hol)
  cv := Complex.continuous_im.comp (cont hol)
  cd := by
    have h := cont ((hol.analyticOnNhd opened).deriv.differentiableOn)
    exact (Complex.continuous_im.comp h).neg.div
      (continuous_cosh.comp continuous_snd) (fun p => (cosh_pos _).ne')
  periodic r _ := by
    rw [show flat L r = flat 0 r + L by simp [flat,add_comm],period _ (inside 0 r)]
  normal s _ r _ := by
    have t := along hol s r _ _ _ (vertical s r) rfl
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r t
    convert h using 1
    simp only [Complex.reCLM_apply, Complex.mul_re,Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  axial s _ r _ := by
    have t := along hol s r _ _ _ (horizontal s r) rfl
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s t
    convert h using 1
    simp
    field_simp

#print axioms profile
end StripField
end
end Klein.Stability
