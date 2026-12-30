import IntegralProgram
import IntegralCombine

/-!
A single pass over all 6,400 nodes simultaneously encloses eleven
quantities. For each row we verify that the rational quadrature lies
between lo / 10¹² and (lo+1) / 10¹². The last row is the area check.
-/
namespace Bolza.Cub
open Gauss
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def lo (k : ℕ) : ℤ := [461471283470,1771536230436,172681109095,1381063667175,
  11393160425642,11729786932,57734227254,356549295,48569933,195705782886,
  12566370614359][k]?.getD 0

def tight (k : ℕ) : Box → Bool
  | .all => false
  | .span a b =>
    decide (lo k * den ≤ a * 10^12) && decide (b * 10^12 ≤ (lo k+1) * den)

def checkTable (t : List (List (List Box))) : Bool :=
  (List.range 11).all fun k => tight k (combine t k)

theorem checked : checkTable trial.table = true := by native_decide

private theorem fromBox {x : ℝ} {k : ℕ} {v : Box} (hx : Box.Holds x v)
    (ok : tight k v = true) :
    (lo k:ℝ)/10^12 ≤ x ∧ x ≤ ((lo k:ℝ)+1)/10^12 := by
  cases v with
  | all => simp [tight] at ok
  | span a b =>
    simp only [tight,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h₁ : (lo k:ℝ) * den ≤ (a:ℝ) * 10^12 := by exact_mod_cast ok.1
    have h₂ : (b:ℝ) * 10^12 ≤ ((lo k:ℝ)+1) * den := by exact_mod_cast ok.2
    rw [Box.Holds] at hx
    constructor <;> apply le_of_mul_le_mul_right _ Box.dp <;> linarith only [hx,h₁,h₂]

theorem quadrature (k : ℕ) (hk : k < 11) :
    (lo k:ℝ)/10^12 ≤ trial.total k ∧ trial.total k ≤ ((lo k:ℝ)+1)/10^12 :=
  fromBox (combine_ok trial k) (List.all_eq_true.mp checked k (List.mem_range.mpr hk))

#print axioms quadrature
end Bolza.Cub
