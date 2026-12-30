import RegOps
import RadialTile

/-! # Exact rational radial polynomials

Each coefficient uses the numerator and denominator from the same
integer recurrence as the real expansion. Only the exponent of the
third variable varies within a radial polynomial. -/
namespace Bolza.Cert
set_option maxHeartbeats 1800000

def radialCoeff (l : ℤ) (m : ℕ) (a : ℤ) (n : ℕ) : ℚ :=
  let u := Radial.state l m a n
  (u.curr : ℚ) / u.den

theorem cast_radialCoeff (l : ℤ) (m : ℕ) (a : ℤ) (n : ℕ) :
    (radialCoeff l m a n : ℝ) = Radial.coeff l m a n := by
  simp only [radialCoeff,Radial.coeff,Rat.cast_div,Rat.cast_intCast]

def radial (l : ℤ) (m : ℕ) (a : ℤ) : ℕ → Poly
  | 0 => const (radialCoeff l m a 0)
  | n+1 => radial l m a n ++ [((0,0,n+1), radialCoeff l m a (n+1))]

theorem val_radial (x y s : ℝ) (l : ℤ) (m : ℕ) (a : ℤ) (n : ℕ) :
    val x y s (radial l m a n) = Radial.expansion l m a n s := by
  induction n with
  | zero => rw [radial,val_const,cast_radialCoeff,Radial.expansion]
  | succ n ih =>
    rw [radial,Radial.expansion]
    unfold val at ih ⊢
    simp only [List.map_append,List.sum_append,ih,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,atom,pow_zero,one_mul,cast_radialCoeff]
    rw [mul_comm]

#print axioms val_radial
end Bolza.Cert
