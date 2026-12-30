import PeriodCoeff

/-! Coordinates of second-kind forms in the reference cohomology basis.
The equations are the vanishing of the classes of two exact differentials,
after clearing the respective factors in their denominators. -/
namespace Bolza.PC

structure ClassForms where
  A : ℤ → ℕ → ℕ → ℂ
  reduce : ∀ (k : ℤ) (n h : ℕ),
    ((k:ℂ) - 5*((n:ℂ)+1/2)) * A (k-1) n h =
      4*((n:ℂ)+1/2) * A k (n+1) h
  advance : ∀ (m : ℤ) (h : ℕ),
    (2*(m:ℂ)+1) * A m 0 h = (2*(m:ℂ)+5) * A (m+4) 0 h
  unit : ∀ (i h : ℕ), i < 4 → h < 4 → A i 0 h = (if h = i then 1 else 0)

end Bolza.PC
