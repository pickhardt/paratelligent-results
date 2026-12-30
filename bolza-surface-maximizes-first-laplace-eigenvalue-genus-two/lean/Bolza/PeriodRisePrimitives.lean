import PeriodLayerBasisData
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact differentials on the regular locus of y² = x⁵ − x.
A primitive is a single Laurent monomial in x and y, allowing the same
formula on both sheets. Its derivative is checked in every local branch.
This uses no analytic continuation of the square root across the punctures. -/
namespace Bolza.PC
open Filter Topology
noncomputable section
set_option maxHeartbeats 1800000

def alpha (k : ℤ) (n : ℕ) (x y : ℂ) : ℂ := x^k * y^(-(2*(n:ℤ)+1))

structure Branch (y : ℂ → ℂ) (x : ℂ) : Prop where
  regular : y x ≠ 0
  diff : DifferentiableAt ℂ y x
  curve : ∀ᶠ z in 𝓝 x, y z ^ 2 = z^5 - z

def ExactPair (a : ℂ) (k : ℤ) (n : ℕ) (b : ℂ) (l : ℤ) (r : ℕ) : Prop :=
  ∃ (c : ℂ) (i j : ℤ), ∀ (y : ℂ → ℂ) (x : ℂ), Branch y x →
    HasDerivAt (fun z => c * (z^i * y z^j))
      (a * alpha k n x (y x) - b * alpha l r x (y x)) x

namespace Branch
variable {y : ℂ → ℂ} {x : ℂ} (h : Branch y x)
include h

theorem equation : y x ^ 2 = x^5 - x := h.curve.self_of_nhds

theorem nonzero : x ≠ 0 := by
  intro hz
  have he := h.equation
  rw [hz] at he
  exact pow_ne_zero 2 (by simpa only [hz] using h.regular : y 0 ≠ 0) (by simpa using he)

theorem derivative : HasDerivAt y ((5*x^4-1)/(2*y x)) x := by
  have d : HasDerivAt (fun z => y z ^ 2) (5*x^4-1) x := by
    apply HasDerivAt.congr_of_eventuallyEq _ h.curve
    simpa using ((hasDerivAt_pow 5 x).sub (hasDerivAt_id' x))
  have e := (h.diff.hasDerivAt.pow 2).unique d
  norm_num at e
  have t : deriv y x = (5*x^4-1)/(2*y x) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) h.regular),mul_comm]
    exact e
  rw [← t]
  exact h.diff.hasDerivAt

omit h in
private theorem monomial_eq (a b k j x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0)
    (e : y^2 = x^5-x) :
    k*(a*x⁻¹)*b + a*(j*(b*y⁻¹)*((5*x^4-1)/(2*y))) =
    (k+5*j/2)*(a*x⁻¹*b) + 2*j*(a*(b/(y^2))) := by
  field_simp
  linear_combination -(10*a*b*j*x*y^2) * e

theorem monomial (k j : ℤ) :
    HasDerivAt (fun z => z^k * y z^j)
      (((k:ℂ)+5*j/2)*(x^(k-1)*y x^j) + 2*j*(x^k*y x^(j-2))) x := by
  have z := hasDerivAt_zpow k x (Or.inl h.nonzero)
  have w := (hasDerivAt_zpow j (y x) (Or.inl h.regular)).comp x h.derivative
  convert z.mul w using 1
  change _ = (k:ℂ) * x^(k-1) * y x^j +
    x^k*((j:ℂ)*y x^(j-1)*((5*x^4-1)/(2*y x)))
  rw [zpow_sub_one₀ h.nonzero,zpow_sub_one₀ h.regular,zpow_sub₀ h.regular j 2,
    zpow_ofNat]
  exact (monomial_eq _ _ _ _ _ _ h.nonzero h.regular h.equation).symm

theorem advance (m : ℤ) :
    x^(m-1)*y x = alpha (m+4) 0 x (y x) - alpha m 0 x (y x) := by
  simp only [alpha,Nat.cast_zero,mul_zero,zero_add,zpow_neg_one,
    zpow_add₀ h.nonzero,zpow_ofNat,zpow_sub_one₀ h.nonzero]
  have hx := h.nonzero
  have hy := h.regular
  field_simp
  linear_combination (x^m) * h.equation

end Branch

theorem reduce_exact (k : ℤ) (n : ℕ) :
    ExactPair ((k:ℂ)-5*((n:ℂ)+1/2)) (k-1) n (4*((n:ℂ)+1/2)) k (n+1) := by
  refine ⟨1,k,-(2*(n:ℤ)+1),?_⟩
  intro y x h
  convert (h.monomial k (-(2*(n:ℤ)+1))).const_mul 1 using 1
  unfold alpha
  rw [show -(2*(n:ℤ)+1)-2 = -(2*↑(n+1)+1) by omega]
  push_cast
  ring

theorem advance_exact (m : ℤ) :
    ExactPair (2*(m:ℂ)+1) m 0 (2*(m:ℂ)+5) (m+4) 0 := by
  refine ⟨-2,m,1,?_⟩
  intro y x h
  convert (h.monomial m 1).const_mul (-2) using 1
  rw [zpow_one,h.advance]
  have e : x^m*y x^((1:ℤ)-2) = alpha m 0 x (y x) := by norm_num [alpha]
  rw [e]
  push_cast
  ring

/-- Coordinates of the α forms need only respect exact differences and
the choice of the four reference classes. -/
structure ClassCoordinates where
  A : ℤ → ℕ → ℕ → ℂ
  exactness : ∀ a k n b l r, ExactPair a k n b l r →
    ∀ h, a * A k n h = b * A l r h
  unit : ∀ (i h : ℕ), i < 4 → h < 4 → A i 0 h = (if h = i then 1 else 0)

def ClassCoordinates.forms (c : ClassCoordinates) : ClassForms where
  A := c.A
  reduce := fun k n => c.exactness _ _ _ _ _ _ (reduce_exact k n)
  advance := fun m => c.exactness _ _ _ _ _ _ (advance_exact m)
  unit := c.unit

#print axioms reduce_exact
#print axioms advance_exact
#print axioms ClassCoordinates.forms
end
end Bolza.PC
