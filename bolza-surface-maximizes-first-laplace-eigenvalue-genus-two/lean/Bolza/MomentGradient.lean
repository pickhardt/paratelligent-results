import MomentCheck
import MomentDiffX
import MomentDiffY
import RegCast
import NineteenCodeQuadratic
import TwentyAxes

/-! # The derivative registers are the Wirtinger derivatives of the raw channels

Both coordinates are evaluated at the same chart point. The finite
comparison is an explicit argument throughout this module. -/
namespace Bolza.Cert
open Radial Quasi.Mirrors
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 50000
attribute [local irreducible] Cub.Trace.reg Gradient.table

theorem disk_derivative (p : Poly) (z : ℂ) :
    (⟨evalDisk (partialX p) z,evalDisk (partialY p) z⟩ : ℂ) =
      wirtinger (evalDisk p) z := by
  rw [wirtinger,(diffX p z).deriv,(diffY p z).deriv]
  apply Complex.ext <;> dsimp <;> ring

private theorem evaluate (v : ℕ → ℝ) (p : Poly) (z : Triangle.Plane)
    (e : (v 8721,v 8722) = z) (a : v 8725 = Triangle.radiusSq z) :
    val (v 8721) (v 8722) (v 8725) p = evalDisk p (Triangle.cpx z) := by
  subst z
  rw [evalDisk,Triangle.radius,a]
  rfl

theorem derivative_channel {i : ℕ} {l : ℤ} {r : Option ℕ} {p : Block}
    (h : gradientAt i l r p = true) (x y : ℝ) :
    Cub.Trace.pair x y i = wirtinger (channel (expansion l) r p)
      (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y))) := by
  obtain ⟨hx,hy⟩ := gradientLookup (i:=i) (l:=l) (r:=r) (p:=p) h
  have e (w : Poly) := evaluate (Cub.Trace.reg x y) w
    (Triangle.chart Triangle.P Triangle.Q (x,y))
    (Cub.Trace.coordinates x y) (Cub.Trace.radius x y)
  have f : evalDisk (chan l r p) = channel (expansion l) r p :=
    funext fun z => val_chan z l r p
  rw [Cub.Trace.pair,Gradient.read x y i hx,Gradient.read x y (i+1) hy,e,e,disk_derivative,f]

private theorem assemble (check : ℕ → ℤ → Option ℕ → Block → Bool)
    (readAt : ∀ i l r p, check i l r p = true → ∀ x y, Cub.Trace.pair x y i =
      wirtinger (channel (expansion l) r p)
        (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y))))
    (h : (check 10091 lT none T1 && check 10253 lT (some 2) T1 &&
      check 10894 lT none T3 && check 11525 lE none E1 && check 12067 lE none E2) = true)
    (x y : ℝ) :
    (∀ i : Fin 3, Cub.Trace.grad x y i = wirtinger (fun z => bareT z i)
      (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y)))) ∧
    (∀ i : Fin 2, Cub.Trace.corr x y i = wirtinger (fun z => bareE z i)
      (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y)))) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨t0,t1⟩,t2⟩,e0⟩,e1⟩ := h
  constructor
  · intro i
    fin_cases i
    · exact readAt _ _ _ _ t0 x y
    · exact readAt _ _ _ _ t1 x y
    · exact readAt _ _ _ _ t2 x y
  · intro i
    fin_cases i
    · exact readAt _ _ _ _ e0 x y
    · exact readAt _ _ _ _ e1 x y

theorem grad_T (h : gradientTest = true) (x y : ℝ) (i : Fin 3) :
    Cub.Trace.grad x y i = wirtinger (fun z => bareT z i)
      (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y))) :=
  (assemble gradientAt (fun _ _ _ _ => derivative_channel) h x y).1 i

theorem corr_E (h : gradientTest = true) (x y : ℝ) (i : Fin 2) :
    Cub.Trace.corr x y i = wirtinger (fun z => bareE z i)
      (Triangle.cpx (Triangle.chart Triangle.P Triangle.Q (x,y))) :=
  (assemble gradientAt (fun _ _ _ _ => derivative_channel) h x y).2 i

#print axioms disk_derivative
#print axioms derivative_channel
#print axioms grad_T
#print axioms corr_E
end Bolza.Cert
