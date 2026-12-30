import MomentTape
import MomentDiff
import RegCompare

/-! # Exact comparisons for five complex derivative registers -/
namespace Bolza.Cert
open Radial

def gradientAt (i : ℕ) (l : ℤ) (r : Option ℕ) (p : Block) : Bool :=
  let c := chan l r p
  Gradient.table[i]? == some (some (partialX c)) && Gradient.table[i+1]? == some (some (partialY c))

def gradientTest : Bool :=
  gradientAt 10091 lT none T1 && gradientAt 10253 lT (some 2) T1 &&
  gradientAt 10894 lT none T3 && gradientAt 11525 lE none E1 &&
  gradientAt 12067 lE none E2

theorem gradientLookup {i : ℕ} {l : ℤ} {r : Option ℕ} {p : Block}
    (h : gradientAt i l r p = true) :
    Gradient.table[i]? = some (some (partialX (chan l r p))) ∧
    Gradient.table[i+1]? = some (some (partialY (chan l r p))) := by
  simp only [gradientAt,Bool.and_eq_true] at h
  exact ⟨eq_of_beq h.1,eq_of_beq h.2⟩

#print axioms gradientLookup
end Bolza.Cert
