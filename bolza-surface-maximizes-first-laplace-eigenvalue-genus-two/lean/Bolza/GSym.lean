import GWeakData
import GScale

/-! # Splitting a weak equation under a symmetry of any order -/
namespace Bolza.Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]

def addPart (U : H ≃ₗᵢ[ℝ] H) (f : H) := (2:ℝ)⁻¹ • (f + U f)
def subPart (U : H ≃ₗᵢ[ℝ] H) (f : H) := (2:ℝ)⁻¹ • (f - U f)

theorem addPart_le (U : H ≃ₗᵢ[ℝ] H) (f : H) : ‖addPart U f‖ ≤ ‖f‖ := by
  rw [addPart,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  linarith only [norm_add_le f (U f),U.norm_map f]

theorem subPart_le (U : H ≃ₗᵢ[ℝ] H) (f : H) : ‖subPart U f‖ ≤ ‖f‖ := by
  rw [subPart,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  linarith only [norm_sub_le f (U f),U.norm_map f]

namespace WeakGraph
variable [CompleteSpace H] [CompleteSpace L] (D : WeakGraph H L)
    (U : H ≃ₗᵢ[ℝ] H) (V : L ≃ₗᵢ[ℝ] L)
    (inv : ∀ v : H × L, (U v.1,V v.2) ∈ D.space ↔ v ∈ D.space)

def separate (a : H) (b : L) : Solution H L where
  a := a
  b := b
  f := (D.solve (a,0)).1
  h := (D.solve (0,b)).1
  df := (D.solve (a,0)).2
  dh := (D.solve (0,b)).2
  scalar := D.scalar a
  vector := D.vector b

include inv in
theorem scalar_map (a : H) :
    D.solve (U a,0) = (U (D.solve (a,0)).1, V (D.solve (a,0)).2) := by
  simpa using D.commutes U V inv (a,0)

include inv in
theorem vector_map (b : L) :
    D.solve (0,V b) = (U (D.solve (0,b)).1, V (D.solve (0,b)).2) := by
  simpa using D.commutes U V inv (0,b)

include inv in
theorem odd_scalar (a : H) :
    (D.solve (subPart U a,0)).1 = subPart U (D.solve (a,0)).1 := by
  rw [show (subPart U a,(0:L)) = (2:ℝ)⁻¹ • ((a,0)-(U a,0)) by ext <;> simp [subPart],
      map_smul,map_sub,D.scalar_map U V inv]
  rfl

include inv in
theorem even_residual (a : H) (b : L) :
    (D.separate (addPart U a) (addPart V b)).residual =
      addPart U (D.separate a b).residual := by
  rw [Solution.residual,Solution.residual]
  simp only [separate]
  rw [show (addPart U a,(0:L)) = (2:ℝ)⁻¹ • ((a,0)+(U a,0)) by ext <;> simp [addPart],
      show ((0:H),addPart V b) = (2:ℝ)⁻¹ • ((0,b)+(0,V b)) by ext <;> simp [addPart]]
  simp only [addPart,map_smul,map_add,map_sub,D.scalar_map U V inv,D.vector_map U V inv,
    Prod.smul_fst,Prod.fst_add]
  module

include inv in
theorem odd_solution (a : H) (b : L) :
    (D.solve (subPart U a,-subPart V b)).2 = subPart V (D.solve (a,-b)).2 := by
  rw [show (subPart U a,-subPart V b) = (2:ℝ)⁻¹ • ((a,-b)-(U a,V (-b))) by
        ext <;> simp [subPart]; module,
      map_smul,map_sub,D.commutes U V inv (a,-b)]
  rfl

#print axioms even_residual
end WeakGraph
end
end Bolza.Green
