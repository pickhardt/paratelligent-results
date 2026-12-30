import MomentDiff
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Horizontal derivative of a sparse disk polynomial

A monomial contributes through its explicit power of the real
coordinate and through the square of the radius. The factors of
the two exponents make the formulas valid also at exponent zero. -/
namespace Bolza.Cert
set_option maxHeartbeats 1600000
noncomputable section

private theorem atomX (t : Term) (z : ℂ) :
    HasDerivAt (fun x : ℝ => atom x z.im (‖(⟨x,z.im⟩ : ℂ)‖^2) t)
      (2 * evalDisk (termX t) z) z.re := by
  obtain ⟨⟨i,j,k⟩,c⟩ := t
  have a := (hasDerivAt_pow i z.re).mul_const (z.im^j)
  have b := ((hasDerivAt_pow 2 z.re).add_const (z.im^2)).pow k
  have d := (a.mul b).mul_const (c : ℝ)
  simp only [evalDisk,termX,val,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,atom,Complex.sq_norm,Complex.normSq_apply,← pow_two]
  convert d using 1
  push_cast
  ring

theorem diffX (p : Poly) (z : ℂ) :
    HasDerivAt (fun x : ℝ => evalDisk p ⟨x,z.im⟩) (2 * evalDisk (partialX p) z) z.re := by
  induction p with
  | nil =>
    simp only [evalDisk,partialX,val_norm,List.flatMap_nil]
    simp only [val,List.map_nil,List.sum_nil,mul_zero]
    exact hasDerivAt_const z.re (0 : ℝ)
  | cons t p ih =>
    have h := (atomX t z).add ih
    simp only [evalDisk,partialX,val_norm,List.flatMap_cons,val_append,mul_add] at h ⊢
    simpa only [val,List.map_cons,List.sum_cons] using h

#print axioms diffX
end
end Bolza.Cert
