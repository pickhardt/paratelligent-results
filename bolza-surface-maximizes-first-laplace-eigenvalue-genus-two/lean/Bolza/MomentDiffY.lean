import MomentDiff
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Derivative of the disk polynomial along the imaginary coordinate

Differentiating a monomial produces the direct imaginary-coordinate
term and the radial term. Both carry the sign and half factor of the
imaginary component of the Wirtinger derivative. -/
namespace Bolza.Cert
set_option Elab.async false
set_option maxHeartbeats 2200000

private theorem atomY (t : Term) (x y : ℝ) :
    HasDerivAt (fun u : ℝ => atom x u (x*x+u*u) t)
      (-2 * val x y (x*x+y*y) (termY t)) y := by
  obtain ⟨⟨i,j,k⟩,c⟩ := t
  have radial : HasDerivAt (fun u : ℝ => x*x+u*u) (y+y) y := by
    simpa using ((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_add (x*x)
  have h := (((hasDerivAt_pow j y).const_mul (x^i)).mul (radial.pow k)).mul_const (c:ℝ)
  convert h using 1
  simp only [val,termY,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,atom]
  push_cast
  ring

private theorem val_head (x y s : ℝ) (t : Term) (p : Poly) :
    val x y s (t :: p) = atom x y s t + val x y s p := by
  simp [val]

theorem diffY (p : Poly) (z : ℂ) :
    HasDerivAt (fun y : ℝ => evalDisk p ⟨z.re,y⟩)
      (-2 * evalDisk (partialY p) z) z.im := by
  simp only [evalDisk,partialY,val_norm,Complex.sq_norm,Complex.normSq_apply]
  induction p with
  | nil => simpa [val] using hasDerivAt_const z.im (0:ℝ)
  | cons t p ih =>
    simp only [val_head,List.flatMap_cons,val_append,mul_add]
    exact (atomY t z.re z.im).add ih

#print axioms diffY
end Bolza.Cert
