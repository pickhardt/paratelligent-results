import KleinTensors

/-! # The two orientations of a quadratic differential
The centered disk has density two at its origin. The square of
this factor and the chosen quarter turn produce the multiplier -4i. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

theorem center_norm (f : Motion) :
    ‖_root_.deriv f.atZ 0‖ = 1 - ‖f.origin‖^2 := by
  rw [f.center_deriv.deriv,norm_mul,f.unit,one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos f.gap]

theorem field_size (b : Bool) (f : Motion) (v : ℂ) :
    ‖bel b ((_root_.deriv f.atZ 0)^2 * v)‖ = (1-‖f.origin‖^2)^2 * ‖v‖ := by
  rw [bel,direct_norm,norm_mul,norm_pow,center_norm]

theorem axial_pull (a : Axial) (e : Bool) (h : a.sign = if e then (1:ℝ) else -1) (z : ℂ) :
    a.harmonic (-Complex.I * z) =
      ((a.c:ℂ) + a.s * Complex.I)^2 * bel e z := by
  unfold Axial.harmonic
  rw [mul_comm Complex.I, h]
  congr 1
  cases e <;> apply Complex.ext <;> simp [bel,direct_value]

theorem phase_square (e : Bool) (v z : ℂ) :
    bel e ((direct e v)^2 * z) = (conj v)^2 * bel e z := by
  cases e <;> simp [bel,direct_value]

theorem axis_unit (a : Axial) :
    ((a.c:ℂ) + a.s * Complex.I) * conj ((a.c:ℂ) + a.s * Complex.I) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_apply]
  simp [←sq,a.unit]

theorem axial_identity (a : Axial) (e : Bool)
    (h : a.sign = if e then (1:ℝ) else -1)
    (D : ℝ) (b v z w r : ℂ)
    (key : b*v = w * ((D/2:ℝ):ℂ) * direct e ((a.c:ℂ) + a.s * Complex.I))
    (tr : b^2 * r = z) :
    (D^2) • bel e (w^2*r) = a.harmonic (-4 * Complex.I * v^2 * z) := by
  let j := (a.c:ℂ) + a.s * Complex.I
  have t : -4 * Complex.I * v^2 * z = -Complex.I * ((D^2:ℝ) • (direct e j ^ 2 * (w^2 * r))) := by
    rw [←tr,show -4 * Complex.I * v^2 * (b^2*r) = -4 * Complex.I * (b*v)^2 * r by ring,
      key,Complex.real_smul]
    push_cast
    dsimp only [j]
    ring
  rw [t,axial_pull a e h,map_smul,phase_square,Complex.real_smul,Complex.real_smul]
  have q : (j * conj j)^2 = 1 := by rw [show j * conj j = 1 from axis_unit a,one_pow]
  rw [mul_pow] at q
  change _ = j^2 * (_ * ((conj j)^2 * _))
  rw [mul_left_comm (j^2),← mul_assoc (j^2),q,one_mul]

#print axioms axial_identity
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
