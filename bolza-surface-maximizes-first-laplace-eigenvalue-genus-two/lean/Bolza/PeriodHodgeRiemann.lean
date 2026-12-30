import PeriodHodgeTorelli
import PeriodGraphPlane

/-! Transfer of the first Riemann bilinear relation through the integral
marking and the fixed Hodge basis. The only change-of-basis input is a
four-by-four matrix identity on the reference lattice generators. -/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 2300000

def omega : Cohom →ₗ[ℂ] Cohom →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => x.1 0 * y.2 0 + x.1 1 * y.2 1 - (y.1 0 * x.2 0 + y.1 1 * x.2 1)
      map_add' := by
        intro a b
        simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
        ring
      map_smul' := by
        intro r a
        simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,
      Pi.add_apply]
    ring
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,
      Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def latticeUnit (i : Fin 4) : Lattice := Pi.single i 1

def extendedCup (A : Polarized) (z w : Ambient) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    z i * w j * (A.cup (latticeUnit i) (latticeUnit j) : ℂ)

structure Riemann {S X : Type} (a : Atlas S X) where
  factor : ℂ
  normalized : ∀ i j,
    omega (a.reference (Change.castVec (latticeUnit i)))
      (a.reference (Change.castVec (latticeUnit j))) =
    factor * (symplectic (latticeUnit i) (latticeUnit j) : ℂ)
  isotropic : ∀ x, ∀ z ∈ (a.cohom x).hol, ∀ w ∈ (a.cohom x).hol,
    extendedCup (a.cohom x) z w = 0

namespace Riemann
variable {S X : Type} {a : Atlas S X} (r : Riemann a)

private def standard : Ambient →ₗ[ℂ] Cohom where
  toFun v := (![v 0,v 1],![v 2,v 3])
  map_add' x y := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  map_smul' t x := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem std (u v : Lattice) :
    omega (standard (Change.castVec u)) (standard (Change.castVec v)) =
      (symplectic u v : ℂ) := by
  change (u 0 : ℂ) * (v 2 : ℂ) + (u 1 : ℂ) * (v 3 : ℂ) -
    ((v 0 : ℂ) * (u 2 : ℂ) + (v 1 : ℂ) * (u 3 : ℂ)) = _
  unfold symplectic
  push_cast
  ring

private theorem resolve (x : Ambient) :
    (∑ i : Fin 4, x i • Change.castVec (latticeUnit i)) = x := by
  funext j
  simp [Finset.sum_apply,Change.castVec,latticeUnit,Pi.single_apply]

private theorem expand (f : Ambient →ₗ[ℂ] Cohom) (x y : Ambient) :
    omega (f x) (f y) =
    ∑ i : Fin 4, ∑ j : Fin 4, x i * y j *
      omega (f (Change.castVec (latticeUnit i))) (f (Change.castVec (latticeUnit j))) := by
  calc
    _ = omega (f (∑ i : Fin 4, x i • Change.castVec (latticeUnit i)))
        (f (∑ j : Fin 4, y j • Change.castVec (latticeUnit j))) := by rw [resolve,resolve]
    _ = _ := by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
        Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem reference (u v : Lattice) :
    omega (a.reference (Change.castVec u)) (a.reference (Change.castVec v)) =
      r.factor * (symplectic u v : ℂ) := by
  rw [← std,expand standard]
  change omega (a.reference.toLinearMap _) (a.reference.toLinearMap _) = _
  rw [expand a.reference.toLinearMap]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [std,LinearEquiv.coe_coe,r.normalized]
  ring

theorem marked (s : S) (u v : Lattice) :
    omega (a.coordinate s (Change.castVec u)) (a.coordinate s (Change.castVec v)) =
      r.factor * ((a.cohom (a.forget s)).cup u v : ℂ) := by
  unfold Atlas.coordinate
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,Change.compatible,Change.compatible,
    r.reference,a.polarized]

theorem transfer (s : S) (x y : Ambient) :
    omega (a.coordinate s x) (a.coordinate s y) =
      r.factor * extendedCup (a.cohom (a.forget s)) x y := by
  change omega ((a.coordinate s).toLinearMap _) ((a.coordinate s).toLinearMap _) = _
  rw [expand (a.coordinate s).toLinearMap]
  simp only [extendedCup,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [LinearEquiv.coe_coe,r.marked]
  ring

include r in
theorem cup (s : S) : PC.CupIsotropic (a.periods s) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have e := r.transfer s x y
  rw [r.isotropic _ x hx y hy,mul_zero] at e
  exact sub_eq_zero.mp e

#print axioms transfer
#print axioms cup
end Riemann
end
end Bolza.PeriodHodge
