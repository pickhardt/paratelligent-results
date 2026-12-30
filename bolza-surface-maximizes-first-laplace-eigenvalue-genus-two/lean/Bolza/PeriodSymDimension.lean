import PeriodSymTrace
import Mathlib.Data.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! No independence assumption on the monic products is needed.
Their positive total trace and symmetry force all three norms to be
positive. The rotation eigencharacters then give independence. -/
namespace Bolza.PeriodSym
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

namespace Products
variable (p : Products Q)

def family (i : Fin 3) := if i = 0 then p.x else if i = 1 then p.y else p.z
def space := Submodule.span ℂ (Set.range p.family)

theorem orthogonal : Pairwise fun i j => ⟪p.family i,p.family j⟫_ℂ = 0 := by
  intro i j h
  have yx := inner_eq_zero_symm.mp p.xy
  have zx := inner_eq_zero_symm.mp p.xz
  have zy := inner_eq_zero_symm.mp p.yz
  fin_cases i <;> fin_cases j <;> simp_all [family,p.xy,p.xz,p.yz]

theorem expand (q : p.space) : ∃ u v w : ℂ, (q : Q) = u • p.x + v • p.y + w • p.z := by
  obtain ⟨q,hq⟩ := q
  change q ∈ Submodule.span ℂ (Set.range p.family) at hq
  change ∃ u v w : ℂ, q = u • p.x + v • p.y + w • p.z
  induction hq using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i,rfl⟩ := hr
    fin_cases i
    · exact ⟨1,0,0,by simp [family]⟩
    · exact ⟨0,1,0,by simp [family]⟩
    · exact ⟨0,0,1,by simp [family]⟩
  | zero => exact ⟨0,0,0,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,v,w,rfl⟩ := ha
    obtain ⟨u',v',w',rfl⟩ := hb
    refine ⟨u+u',v+v',w+w',?_⟩
    simp only [add_smul,add_add_add_comm]
  | smul r t _ ht =>
    obtain ⟨u,v,w,rfl⟩ := ht
    exact ⟨r*u,r*v,r*w,by simp only [smul_add,mul_smul]⟩

end Products

namespace Mass
variable {p : Products Q} (a : Mass p)
include a

theorem nonzero (i : Fin 3) : p.family i ≠ 0 := by
  have h := a.traceBound
  unfold Products.trace at h
  intro e
  have z : ‖p.family i‖^2 = 0 := by rw [e,norm_zero]; norm_num
  fin_cases i
  · change ‖p.x‖^2 = 0 at z
    linarith only [p.weights.1,p.weights.2,h,z]
  · change ‖p.y‖^2 = 0 at z
    linarith only [p.weights.1,p.weights.2,h,z]
  · change ‖p.z‖^2 = 0 at z
    linarith only [p.weights.1,p.weights.2,h,z]

theorem independent : LinearIndependent ℂ p.family :=
  linearIndependent_of_ne_zero_of_inner_eq_zero a.nonzero p.orthogonal

theorem rank : Module.finrank ℂ p.space = 3 :=
  (finrank_span_eq_card a.independent).trans (Fintype.card_fin _)

theorem real_rank : Module.finrank ℝ p.space = 6 := by
  have c : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  rw [← Module.finrank_mul_finrank ℝ ℂ p.space,a.rank,c]

theorem dimension {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : H ≃ₗᵢ[ℝ] p.space) : Module.finrank ℝ H = 6 :=
  e.toLinearEquiv.finrank_eq.trans a.real_rank

#print axioms dimension
end Mass
end
end Bolza.PeriodSym
