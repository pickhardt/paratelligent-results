import JBWeight
/-! The Cartesian jet of each signed radial monomial, including
the origin and the two cases where a Wirtinger derivative vanishes. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

namespace Jet
theorem append_value (w : ℂ) (d : Bool → ℂ) (f : Jet) (n : ℕ) :
    (append w d f n).value = f.value * w^n := by
  induction n with
  | zero => simp [append]
  | succ n ih => simp only [append,times,ih,pow_succ,mul_assoc]

theorem append_dx (w : ℂ) (d : Bool → ℂ) (f : Jet) (n : ℕ) (b : Bool) :
    (append w d f n).first b = f.first b * w^n + (n:ℂ) * f.value * d b * w^(n-1) := by
  induction n with
  | zero => simp [append]
  | succ n ih =>
    simp only [append,times,ih,append_value,Nat.succ_sub_one,Nat.cast_add,Nat.cast_one,pow_succ]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one,pow_succ,Nat.cast_add,Nat.cast_one]
      ring

theorem hol (z : ℂ) (k l : ℕ) :
    (mon z k l).first false - Complex.I * (mon z k l).first true =
      2 * k * (z^(k-1) * conj z^l) := by
  simp [mon,append_dx,append_value,start,direction]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem anti (z : ℂ) (k l : ℕ) :
    (mon z k l).first false + Complex.I * (mon z k l).first true =
      2 * l * (z^k * conj z^(l-1)) := by
  simp [mon,append_dx,append_value,start,direction]
  ring_nf
  simp [Complex.I_sq]
  ring
end Jet

def diskCoord (x : Point) := (x.r:ℂ) * osc x.θ

theorem osc_add (x y : ℝ) : osc x * osc y = osc (x+y) := by
  apply Complex.ext <;> simp [osc,cos_add,sin_add]
  ring

theorem osc_pow (x : ℝ) (n : ℕ) : (osc x)^n = osc (n*x) := by
  induction n with
  | zero => simp [osc]; rfl
  | succ n ih => rw [pow_succ,ih,osc_add,Nat.cast_succ,add_mul,one_mul]

theorem polar (x : Point) (k l : ℕ) :
    diskCoord x ^ k * conj (diskCoord x)^l =
      (x.r:ℂ)^(k+l) * osc ((k-l:ℝ)*x.θ) := by
  have q : conj (osc x.θ) = osc (-x.θ) := by apply Complex.ext <;> simp [osc]
  rw [diskCoord,map_mul,Complex.conj_ofReal,q,mul_pow,mul_pow,mul_mul_mul_comm,
    ← pow_add,osc_pow,osc_pow,osc_add]
  congr 2
  ring
#print axioms polar
end
end Klein.Stability.Tiles
