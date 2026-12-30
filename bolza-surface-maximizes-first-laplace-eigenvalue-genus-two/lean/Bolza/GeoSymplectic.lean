import PeriodHodgeRiemann

/-! Standard coordinates on the integral cohomology of a marked
genus-two curve. We derive the formula for its complexification. -/
namespace Bolza.Geo
open PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000

def integral : Lattice →ₗ[ℤ] Lattice →ₗ[ℤ] ℤ where
  toFun x :=
    { toFun := symplectic x
      map_add' := by intros; simp only [symplectic,Pi.add_apply]; ring
      map_smul' := by intros; simp only [symplectic,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,symplectic,Pi.add_apply]
    ring
  map_smul' s x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,symplectic,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

def cross : Ambient →ₗ[ℂ] Ambient →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => x 0*y 2 + x 1*y 3 - (y 0*x 2 + y 1*x 3)
      map_add' := by intros; simp only [Pi.add_apply]; ring
      map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply]
    ring
  map_smul' s x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply]
    ring

theorem cross_skew (v w : Ambient) : cross v w = -cross w v := by
  simp [cross]

theorem cross_int (x y : Lattice) :
    cross (Change.castVec x) (Change.castVec y) = (symplectic x y : ℂ) := by
  simp [cross,Change.castVec,symplectic]
  ring

/-- The first Riemann relation is supplied in symplectic period
coordinates. The integral form is fixed once for all fibers. -/
structure PeriodSpace where
  hol : Submodule ℂ Ambient
  rank : Module.finrank ℂ hol = 2
  riemann : ∀ v ∈ hol, ∀ w ∈ hol, cross v w = 0

namespace PeriodSpace
variable (p : PeriodSpace)
def polarized : Polarized := ⟨integral,p.hol,p.rank⟩

private theorem reconstruct (v : Ambient) :
    (∑ i : Fin 4, v i • Change.castVec (latticeUnit i)) = v := by
  funext j
  simp [latticeUnit,Change.castVec,Finset.sum_apply,Pi.single_apply]

theorem extend (v w : Ambient) : extendedCup p.polarized v w = cross v w := by
  calc
    _ = cross (∑ i : Fin 4, v i • Change.castVec (latticeUnit i))
        (∑ j : Fin 4, w j • Change.castVec (latticeUnit j)) := by
      simp only [extendedCup,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [cross_int]
      exact mul_left_comm _ _ _
    _ = _ := by rw [reconstruct,reconstruct]

end PeriodSpace
#print axioms PeriodSpace.extend
end
end Bolza.Geo
