import JBMon
/-! Signed Fourier terms in the disk chart. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

def up (i a : ℕ) := (freqZ i).toNat+a
def down (i a : ℕ) := (-freqZ i).toNat+a
def W (e : ℤ) (x : Point) (f : Jet) : ℂ :=
  if e=0 then f.value else (1-(x.r:ℂ)^2) * (f.first false - (e:ℂ) * Complex.I * f.first true)
def shiftPhase (e : ℤ) (x : Point) := osc (-(e:ℝ)*x.θ)

theorem shifted (i a : ℕ) (x : Point) (e : ℤ) (k l : ℕ)
    (eq1 : k+l = exponent e i a) (eq2 : (k:ℤ)-l = freqZ i-e) :
    diskCoord x ^ k * conj (diskCoord x)^l =
    (x.r:ℂ)^exponent e i a * (shiftPhase e x * osc ((freqZ i:ℝ)*x.θ)) := by
  have h : (k:ℝ)-l = (freqZ i:ℝ)-e := by exact_mod_cast eq2
  rw [polar,eq1,h,shiftPhase,osc_add]
  congr 2
  ring

theorem transform (e : ℤ) (he : e=0 ∨ e=1 ∨ e= -1) (i a : ℕ) (x : Point) :
    W e x (Jet.mon (diskCoord x) (up i a) (down i a)) =
      ((scaleW e x.r * (mult e i a * x.r^exponent e i a) : ℝ):ℂ) *
      (shiftPhase e x * osc ((freqZ i:ℝ)*x.θ)) := by
  have hi : up i a + down i a = mdeg i+2*a := by unfold up down mdeg; omega
  have hj : (up i a:ℤ)-down i a = freqZ i := by unfold up down; omega
  rcases he with rfl | rfl | rfl
  · simp only [W,if_true,Jet.val,scaleW,mult,Int.cast_one,one_mul,Complex.ofReal_pow]
    exact shifted i a x 0 _ _ (by simpa [exponent] using hi) (by omega)
  · have m : mult 1 i a = 2 * (up i a:ℤ) := by simp only [mult,one_ne_zero,if_false]; omega
    simp only [W,one_ne_zero,if_false,Int.cast_one,one_mul,Jet.hol,m,scaleW]
    push_cast
    by_cases hu : up i a = 0
    · rw [hu]; simp
    rw [shifted i a x 1 (up i a - 1) (down i a) (by simp [exponent]; omega) (by omega)]
    ring
  · have m : mult (-1) i a = 2 * (down i a:ℤ) := by
      simp only [mult,neg_eq_zero,one_ne_zero,if_false]; omega
    simp only [W,neg_eq_zero,one_ne_zero,if_false,Int.cast_neg,Int.cast_one,neg_mul,one_mul,
      sub_neg_eq_add,Jet.anti,m,scaleW]
    push_cast
    by_cases hu : down i a = 0
    · rw [hu]; simp
    rw [shifted i a x (-1) (up i a) (down i a - 1) (by simp [exponent]; omega) (by omega)]
    ring
#print axioms transform
end
end Klein.Stability.Tiles
