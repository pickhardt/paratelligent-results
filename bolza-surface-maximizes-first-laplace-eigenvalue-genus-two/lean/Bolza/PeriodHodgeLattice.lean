import PeriodHodgeClass

/-! Complexification of changes of integral marking. This file works in
bases of the two free cohomology lattices. The complex extension and its
inverse are constructed from the integral map alone. -/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators ComplexConjugate

abbrev Lattice := Fin 4 → ℤ
abbrev Ambient := Fin 4 → ℂ
abbrev Change := Lattice ≃ₗ[ℤ] Lattice

namespace Change

def castVec : Lattice →ₗ[ℤ] Ambient where
  toFun v i := (v i : ℂ)
  map_add' x y := by funext i; simp
  map_smul' r x := by funext i; simp

private theorem resolution {R : Type} [CommRing R] (x : Fin 4 → R) :
    (∑ i : Fin 4, x i • (Pi.single i 1 : Fin 4 → R)) = x := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem ext (f g : Ambient →ₗ[ℂ] Ambient)
    (h : ∀ u : Lattice, f (castVec u) = g (castVec u)) : f = g := by
  have key (i : Fin 4) : f (Pi.single i 1) = g (Pi.single i 1) := by
    have e : castVec (Pi.single i 1) = Pi.single i 1 := by
      funext j
      simp [castVec,Pi.single_apply]
    rw [← e,h]
  apply LinearMap.ext
  intro x
  rw [← resolution x]
  simp only [map_sum,map_smul,key]

def extend (e : Change) : Ambient →ₗ[ℂ] Ambient where
  toFun x := ∑ i : Fin 4, x i • castVec (e (Pi.single i 1))
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem on_lattice (e : Change) (v : Lattice) : extend e (castVec v) = castVec (e v) := by
  calc
    _ = ∑ i : Fin 4, (v i : ℂ) • castVec (e (Pi.single i 1)) := rfl
    _ = castVec (e (∑ i : Fin 4, v i • Pi.single i (1:ℤ))) := by
      simp only [map_sum,map_smul,Int.cast_smul_eq_zsmul]
    _ = _ := by rw [resolution]

theorem comp (e f : Change) : (extend f).comp (extend e) = extend (e.trans f) := by
  apply ext
  intro u
  rw [LinearMap.comp_apply,on_lattice,on_lattice,on_lattice]
  rfl

theorem inv (e : Change) (x : Ambient) : extend e.symm (extend e x) = x := by
  have t : (extend e.symm).comp (extend e) = LinearMap.id := by
    apply ext
    intro u
    rw [LinearMap.comp_apply,on_lattice,on_lattice,LinearEquiv.symm_apply_apply]
    rfl
  exact DFunLike.congr_fun t x

def complexify (e : Change) : Ambient ≃ₗ[ℂ] Ambient where
  toLinearMap := extend e
  invFun := extend e.symm
  left_inv := inv e
  right_inv := inv e.symm

theorem compatible (e : Change) (x : Lattice) :
    complexify e (castVec x) = castVec (e x) := on_lattice e x

theorem real (e : Change) (x : Ambient) :
    complexify e (fun i => conj (x i)) = fun i => conj ((complexify e x) i) := by
  change extend e _ = fun i => conj ((extend e x) i)
  funext i
  simp [extend,castVec,Finset.sum_apply]

#print axioms compatible
#print axioms real
end Change
end
end Bolza.PeriodHodge
