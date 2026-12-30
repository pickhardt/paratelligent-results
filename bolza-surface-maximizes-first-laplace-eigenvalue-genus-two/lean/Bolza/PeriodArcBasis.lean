import PeriodArcPositive
import PeriodArcIntegral
import PeriodDirect

/-! The four explicit circles separate cohomology. This is independence
over ℂ. No assertion about a basis of the integral homology lattice is
needed to use them for period evaluation. -/
namespace Bolza.PC
open PeriodHodge
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem round_nonzero (h : ℕ) : round.period h 0 ≠ 0 := by
  rw [round_integral]
  exact mul_ne_zero Complex.I_ne_zero (RoundPath.arc_positive h)

theorem circles_independent : Cycle.Independent circles :=
  circles_independent_iff.mpr (fun i => round_nonzero i.val)

def circleMatrix (a : Parameters) :=
  measuredMatrix circles_independent (fun i => (circles i).diskLift a ((circles_round i).small a))

theorem circleMatrix_eq (a : Parameters) (h j : ℕ) (hh : h < 4) (hj : j < 2) :
    circleMatrix a h j = a.C h j :=
  measured_eq circles_independent circles_round _ h j hh hj

theorem circleMatrix_bounds (a : Parameters) : Enclosed (circleMatrix a) :=
  measured_bounds circles_independent circles_round _

theorem circle_bijective (P : Cohom →ₗ[ℂ] (Fin 4 → ℂ)) (f : ℕ → Cohom)
    (ref : ∀ i : Fin 4, P (f i.val) = Cycle.reference circles i) :
    Function.Bijective P := by
  have surj : Function.Surjective P := by
    intro v
    let b := Cycle.periodBasis circles circles_independent
    refine ⟨∑ i : Fin 4, b.repr v i • f i.val, ?_⟩
    rw [map_sum]
    conv => rhs; rw [← b.sum_repr v]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,ref]
    unfold b Cycle.periodBasis
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have dim : Module.finrank ℂ Cohom = Module.finrank ℂ (Fin 4 → ℂ) := by
    simp [Cohom,PeriodHodge.Pair,Module.finrank_prod,Module.finrank_pi]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩

#print axioms round_nonzero
#print axioms circles_independent
#print axioms circleMatrix_eq
#print axioms circleMatrix_bounds
#print axioms circle_bijective
end
end Bolza.PC
