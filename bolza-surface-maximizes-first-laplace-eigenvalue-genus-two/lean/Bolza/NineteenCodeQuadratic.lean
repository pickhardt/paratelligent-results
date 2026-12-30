import NineteenCodeChart
import NineteenCodeMomentsOps
import Mathlib.Data.Complex.Norm

/-! # Pointwise quadratic moments used by the deformation calculation

The two entries at a time below are the real and imaginary registers
of the polynomial code. -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
attribute [local irreducible] reg
variable (x y : ℝ)

def pair (j : ℕ) : ℂ := ⟨reg x y j, reg x y (j+1)⟩
def mu : Fin 3 → ℂ := ![pair x y 12165,pair x y 12168,pair x y 12171]
def grad : Fin 3 → ℂ := ![pair x y 10091,pair x y 10253,pair x y 10894]
def corr : Fin 2 → ℂ := ![pair x y 11525,pair x y 12067]

def meanMu := (∑ i, ‖mu x y i‖^2)/3
def firstEnergy := 4 * ∑ i, ‖grad x y i‖^2
def pairEnergy := 4 * ∑ i, ‖corr x y i‖^2

theorem mean_eq : reg x y 12184 = meanMu x y := by
  rw [r12184,r12183,r12182,r12181,r12180,r12179,r12178,r12177,r12176,
    r12175,r12174,r12173,r27,r26]
  simp [meanMu,Fin.sum_univ_succ,mu,pair,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem grad_eq : reg x y 12201 = firstEnergy x y := by
  rw [r12201,r12200,r12199,r12198,r12197,r12196,r12195,r12194,r12193,
    r12192,r12191,r12190,r37]
  simp [firstEnergy,Fin.sum_univ_succ,grad,pair,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem corr_eq : reg x y 13381 = pairEnergy x y := by
  rw [r13381,r13380,r13379,r13378,r13377,r13376,r13375,r13374,r37]
  simp [pairEnergy,Fin.sum_univ_succ,corr,pair,Complex.sq_norm,Complex.normSq_apply]
  ring

#print axioms mean_eq
#print axioms grad_eq
#print axioms corr_eq
end
end Bolza.Cub.Trace
