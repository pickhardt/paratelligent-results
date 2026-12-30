import PeriodGraphCharacters
import PeriodGraphRegular
import PeriodGraphMonic

/-! From marked periods and the second-kind bilinear identity to the
monic reference data. The bilinear identity is taken for arbitrary
residue-free Laurent expansions at the single point at infinity.
All the local regularity and coefficient calculations for its use
on the four specified forms are proved here. -/
namespace Bolza.PC
open PeriodHodge (Cohom)
noncomputable section
set_option maxHeartbeats 1300000

/-- A convergent Laurent expansion with a positive stride. Powers
whose coefficients vanish may be omitted from the progression. -/
structure Laurent (i : ℕ) where
  start : ℤ
  step : ℕ
  pos : 0 < step
  coeff : ℕ → ℂ
  sum : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
    HasSum (fun n : ℕ => coeff n * t^(start + (step:ℤ)*n))
      ((Infinity.x t)^i * deriv Infinity.x t / Infinity.y t)
  clean : ∀ n : ℕ, start + (step:ℤ)*n ≠ -1

namespace Laurent

def exponent {i : ℕ} (a : Laurent i) (n : ℕ) := a.start + (a.step:ℤ)*n

def expansion (i : ℕ) : Laurent i where
  start := 2-2*(i:ℤ)
  step := 8
  pos := by decide
  coeff := atInfinity
  sum := Infinity.expansion i
  clean := no_residue i

/-- The coefficient of t⁻¹ in the product of the primitive of a and b. -/
def pairing {i j : ℕ} (a : Laurent i) (b : Laurent j) : ℂ :=
  ∑' p : ℕ × ℕ, if a.exponent p.1 + 1 + b.exponent p.2 = -1
    then a.coeff p.1 / ((a.exponent p.1 : ℂ) + 1) * b.coeff p.2 else 0

theorem expansion_pairing (i : ℕ) (hi : i < 2) :
    (expansion i).pairing (expansion (3-i)) = 4/(3-2*(i:ℂ)) :=
  residue_eq i hi

end Laurent

/-- The marked second-kind bilinear relation for the monic forms.
The left factor is holomorphic, the right factor may have a pole
at infinity. The norm removes the orientation convention. -/
def SecondKind (form : ℕ → Cohom) : Prop :=
  (∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 → Infinity.y t ≠ 0 ∧
    Infinity.y t ^ 2 = Infinity.x t ^ 5 - Infinity.x t) →
  ∀ i j : ℕ, i < 4 → j < 4 → FiniteRegular i → FiniteRegular j →
    ∀ (a : Laurent i) (b : Laurent j), 0 ≤ a.start →
      ‖cupForm (form i) (form j)‖ = 2*Real.pi*‖a.pairing b‖/(8*Real.pi)

structure MonicSource (S : ℝ) extends TurnData S where
  positive : 0 < S
  secondKind : SecondKind form

namespace MonicSource
variable {S : ℝ} (m : MonicSource S)

theorem bilinear (i : ℕ) (hi : i < 2) :
    ‖cupForm (m.form i) (m.form (3-i))‖ = 2*Real.pi*‖residue i‖/(8*Real.pi) := by
  exact m.secondKind (fun _ ht h => ⟨Infinity.nonzero ht h, Infinity.curve ht h⟩)
    i (3-i) (by omega) (by omega) (finite_regular i) (finite_regular (3-i))
    (Laurent.expansion i) (Laurent.expansion (3-i))
    (by change 0 ≤ 2-2*(i:ℤ); omega)

def monic : Monic S where
  form := m.form
  scale := m.scale
  size := m.size
  zero := m.zero
  one := m.one
  rotation := m.toTurnData.rotation m.positive
  bilinear := m.bilinear

def marking : m.monic.Marking m.cycles where
  periods := m.periods
  faithful := m.faithful
  reference := m.reference

#print axioms Laurent.expansion_pairing
#print axioms monic
#print axioms marking
end MonicSource
end
end Bolza.PC
