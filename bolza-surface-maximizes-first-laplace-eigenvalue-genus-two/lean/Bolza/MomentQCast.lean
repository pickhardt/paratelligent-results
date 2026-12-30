import MomentQCheck
import NineteenCodeQuadratic
import NineteenTilesBase

/-! # The Beltrami polynomials of the reference disk -/
namespace Bolza.Cert
open Triangle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 50000
attribute [local irreducible] Cub.Trace.reg Gradient.table

def beltrami (z : ℂ) (i : ℕ) :=
  (((1-‖z‖^2)^2/4 : ℝ) : ℂ) * star (Mirror.Q.component (fun n => z^n) i)

theorem inv_eval (x y s : ℝ) : val x y s inverseDensity = (1-s)^2/4 := by
  simp only [inverseDensity,val_mul,val_add,val_neg,val_S,val_const,Rat.cast_div,
    Rat.cast_one,Rat.cast_ofNat]
  ring

private theorem chart_eval (v : ℕ → ℝ) (p : Poly) (z : Plane)
    (e : (v 8721,v 8722) = z) (a : v 8725 = radiusSq z) :
    val (v 8721) (v 8722) (v 8725) p =
      val (cpx z).re (cpx z).im (‖cpx z‖^2) p := by
  subst z
  rw [radius,a]
  rfl

theorem mu_read {j i : ℕ} (h : muAt j i = true) (x y : ℝ) :
    Cub.Trace.pair x y j = beltrami (cpx (chart P Q (x,y))) i := by
  obtain ⟨hr,hi⟩ := muLookup (j:=j) (i:=i) h
  have e (p : Poly) := chart_eval (Cub.Trace.reg x y) p (chart P Q (x,y))
    (Cub.Trace.coordinates x y) (Cub.Trace.radius x y)
  let z := cpx (chart P Q (x,y))
  obtain ⟨r,k⟩ := val_qpoly z (‖z‖^2) i
  rw [Cub.Trace.pair, Gradient.read x y j hr, Gradient.read x y (j+1) hi,e,e,
    val_neg,val_mul,val_mul,inv_eval,r,k]
  apply Complex.ext <;> simp only [beltrami,z,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    zero_mul,add_zero,sub_zero,mul_neg,neg_zero]

private theorem collect_mu (test : ℕ → ℕ → Bool)
    (readAt : ∀ j i, test j i = true → ∀ x y, Cub.Trace.pair x y j =
      beltrami (cpx (chart P Q (x,y))) i)
    (h : (test 12165 0 && test 12168 1 && test 12171 2) = true)
    (x y : ℝ) (i : Fin 3) :
    Cub.Trace.mu x y i = beltrami (cpx (chart P Q (x,y))) i.val := by
  simp only [Bool.and_eq_true] at h
  fin_cases i
  · exact readAt _ _ h.1.1 x y
  · exact readAt _ _ h.1.2 x y
  · exact readAt _ _ h.2 x y

theorem mu_eq (h : muTest = true) (x y : ℝ) (i : Fin 3) :
    Cub.Trace.mu x y i = beltrami (cpx (chart P Q (x,y))) i.val :=
  collect_mu muAt (fun j i => mu_read (j:=j) (i:=i)) h x y i

#print axioms mu_eq
end
end Bolza.Cert
