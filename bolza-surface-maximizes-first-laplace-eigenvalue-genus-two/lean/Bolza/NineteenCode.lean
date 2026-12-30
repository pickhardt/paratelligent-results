import NineteenCodeChart
import NineteenCodeOutputOps

/-! # The three traces are squared component sums

These are real registers of the exact program. The Jacobian and metric
factor come from the same evaluation as the component values. No input
about the values or derivatives of a lifted mode is used here. -/
namespace Bolza.Cub.Trace
open Triangle
noncomputable section
set_option maxHeartbeats 3000000

set_option maxRecDepth 50000
variable (x y : ℝ)

def T : Fin 3 → ℝ := ![reg x y 10033, reg x y 10244, reg x y 10836]
def U : Fin 4 → ℝ := ![reg x y 12837, reg x y 12838, reg x y 13363, reg x y 13364]
def E : Fin 2 → ℝ := ![reg x y 11469, reg x y 12009]

private theorem arbitrary (p : Program) (start : Array ℝ)
    (h : start = ((runR p.setup #[]).push x).push y)
    (k i : ℕ) (idx : p.out[k]? = some i) :
    p.density k x y = readR (runR p.code start) i := by
  rw [Program.density,idx,h]
  rfl

theorem output (k i : ℕ) (idx : trial.out[k]? = some i) :
    trial.density k x y = reg x y i := by
  exact arbitrary x y trial (base x y) rfl k i idx

#print axioms output

attribute [local irreducible] reg

theorem densityArea : trial.density 10 x y = 96 * area x y := by
  refine (output x y 10 13400 (by rfl)).trans ?_
  rw [r13400,jac_weight]

set_option maxRecDepth 900

private theorem polyT (j g a b c : ℝ) :
    j * ((a*a+b*b+c*c) * g) = (j*g) * ∑ i : Fin 3, (![a, b, c] i)^2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem valT : reg x y 13390 = 96 * area x y * ∑ i, (T x y i)^2 := by
  rw [r13390,r12315,r12189,r12188,r12187,r12185,r12186,← jac_weight]
  exact polyT (reg x y 8715) (reg x y 8733) (reg x y 10033) (reg x y 10244) (reg x y 10836)

theorem densityT : trial.density 0 x y =
    96 * (jac P Q (x,y) * (4/(1-radiusSq (chart P Q (x,y)))^2)) * ∑ i, (T x y i)^2 :=
  (output x y 0 13390 (by rfl)).trans (valT x y)

private theorem polyU (j g a b c d : ℝ) :
    j * ((a*a+b*b+(c*c+d*d)) * g) = (j*g) * ∑ i : Fin 4, (![a, b, c, d] i)^2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem valU : reg x y 13392 = 96 * area x y * ∑ i, (U x y i)^2 := by
  rw [r13392,r13369,r13368,r13367,r13366,r13365,r12841,r12840,r12839,← jac_weight]
  exact polyU (reg x y 8715) (reg x y 8733) (reg x y 12837) (reg x y 12838) (reg x y 13363) (reg x y 13364)

theorem densityU : trial.density 2 x y =
    96 * (jac P Q (x,y) * (4/(1-radiusSq (chart P Q (x,y)))^2)) * ∑ i, (U x y i)^2 :=
  (output x y 2 13392 (by rfl)).trans (valU x y)

private theorem polyE (j g a b : ℝ) :
    j * ((a*a+b*b) * g) = (j*g) * ∑ i : Fin 2, (![a, b] i)^2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem valE : reg x y 13393 = 96 * area x y * ∑ i, (E x y i)^2 := by
  rw [r13393,r13373,r13372,r13371,r13370,← jac_weight]
  exact polyE (reg x y 8715) (reg x y 8733) (reg x y 11469) (reg x y 12009)

theorem densityE : trial.density 3 x y =
    96 * (jac P Q (x,y) * (4/(1-radiusSq (chart P Q (x,y)))^2)) * ∑ i, (E x y i)^2 :=
  (output x y 3 13393 (by rfl)).trans (valE x y)

#print axioms densityArea
#print axioms densityT
#print axioms densityU
#print axioms densityE
end
end Bolza.Cub.Trace
