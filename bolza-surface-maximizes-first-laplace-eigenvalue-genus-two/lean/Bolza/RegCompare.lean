import RegEval
import RegChannel

/-! # A finite test of the nine register identities

Each term of the conjunction compares two lists of exact rational
monomials. A failed lookup or unsupported computation cannot pass. -/
namespace Bolza.Cert
open Radial

def testAt (i : ℕ) (l : ℤ) (r : Option ℕ) (p : Block) : Bool :=
  table[i]? == some (some (chan l r p))

def verify : Bool :=
  testAt 10033 lT none T1 && testAt 10244 lT (some 2) T1 && testAt 10836 lT none T3 &&
  testAt 12837 lU none U01 && testAt 12838 lU (some 1) U01 &&
  testAt 13363 lU none U23 && testAt 13364 lU (some 3) U23 &&
  testAt 11469 lE none E1 && testAt 12009 lE none E2

theorem lookup {i : ℕ} {l : ℤ} {r : Option ℕ} {p : Block} (a : testAt i l r p = true) :
    table[i]? = some (some (chan l r p)) := eq_of_beq a
#print axioms lookup
end Bolza.Cert
