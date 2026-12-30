import JMPhase
import JBMean
import LBNames
/-! # The induced unitary representation

A source component i is moved to the point g(i) and multiplied by
the cubic character of the stabilizer. -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

open ComplexColumn (valid)
open Column.Trial (inverseIndex)

variable (g : Column.G) (h : g ∈ Column.group)

def perm : Equiv.Perm (Fin 8) where
  toFun i := ⟨(g.perm i).1,(valid g h i i.isLt).2.2.1⟩
  invFun i := ⟨inverseIndex g i,(valid g h i i.isLt).1⟩
  left_inv i := Fin.ext (valid g h i i.isLt).2.2.2
  right_inv i := Fin.ext (valid g h i i.isLt).2.1

def act : Vec →ₗᵢ[ℂ] Vec where
  toFun v := (WithLp.equiv 2 _).symm fun j =>
    Gallery.phase g j.val * v ((perm g h).symm j)
  map_add' u v := by ext j; exact mul_add _ _ _
  map_smul' r v := by ext j; exact mul_left_comm _ _ _
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine Eq.trans ?_ (Equiv.sum_comp (perm g h).symm (fun j => ‖v j‖^2))
    apply sum_congr rfl
    intro j _
    change ‖Gallery.phase g j.val * v ((perm g h).symm j)‖^2 = _
    rw [norm_mul,Gallery.phase,norm_pow,parameters,norm_geoPhase,one_pow,one_mul]

def U : Vec ≃ₗᵢ[ℂ] Vec := LinearIsometryEquiv.ofSurjective (act g h)
  (LinearMap.surjective_of_injective (f:=(act g h).toLinearMap) (act g h).injective)

theorem move (v : Vec) (i : Fin 8) :
    U g h v (perm g h i) = parameters 5^(g.perm i).2 * v i := by
  change Gallery.phase g ((perm g h i).val) * v ((perm g h).symm (perm g h i)) = _
  rw [Equiv.symm_apply_apply]
  change parameters 5^(g.perm (inverseIndex g (g.perm i).1)).2 * v i = _
  rw [(valid g h i i.isLt).2.2.2]

def carrier (n : Face) := U (rep n) (member n)

#print axioms move

end
end Klein.Stability.Tiles.Atlas

