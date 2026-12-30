import MomentCheck
import MomentQPoly

/-! # Three complex Beltrami coefficients

The inverse conformal density is (1 - S)^2 / 4. Conjugating the
quadratic differential reverses the sign of its imaginary register. -/
namespace Bolza.Cert

def inverseDensity : Poly :=
  let d := add (const 1) (neg S)
  mul (mul d d) (const (1/4))

def muAt (j i : ℕ) : Bool :=
  Gradient.table[j]? == some (some (mul inverseDensity (qpoly i).1)) &&
  Gradient.table[j+1]? == some (some (neg (mul inverseDensity (qpoly i).2)))

def muTest : Bool := muAt 12165 0 && muAt 12168 1 && muAt 12171 2

theorem muLookup {j i : ℕ} (h : muAt j i = true) :
    Gradient.table[j]? = some (some (mul inverseDensity (qpoly i).1)) ∧
    Gradient.table[j+1]? = some (some (neg (mul inverseDensity (qpoly i).2))) := by
  simp only [muAt,Bool.and_eq_true] at h
  exact ⟨eq_of_beq h.1, eq_of_beq h.2⟩

#print axioms muLookup
end Bolza.Cert
