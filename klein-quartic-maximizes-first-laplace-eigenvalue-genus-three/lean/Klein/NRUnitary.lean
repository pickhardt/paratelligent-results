import NRQuadratic
/-! A faithful special unitary action on canonical forms suffices. -/

namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

def one : M := fun i j => if i = j then 1 else 0
def dagger (A : M) : M := fun i j => conj (A j i)
def adj (A : M) : M := fun i j =>
  A (j+1) (i+1) * A (j+2) (i+2) - A (j+1) (i+2) * A (j+2) (i+1)

theorem cof_eq (A : M) : cof A = tr (adj A) := by
  unfold cof tr adj
  change _ = A 1 1 * A 2 2 - A 1 2 * A 2 1 + (A 2 2 * A 0 0 - A 2 0 * A 0 2) +
    (A 0 0 * A 1 1 - A 0 1 * A 1 0)
  ring

theorem invert (A : M) (d : det A = 1) : mult (adj A) A = one := by
  funext i j
  have r : ((2:Fin 3)+2) = 1 := rfl
  have s : ((1:Fin 3)+2) = 0 := rfl
  have t : ((2:Fin 3)+1) = 0 := rfl
  have l : ((1:Fin 3)+1) = 2 := rfl
  unfold det at d
  have h : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases h i with rfl|rfl|rfl <;> rcases h j with rfl|rfl|rfl <;>
    simp +decide [mult,adj,one,Fin.sum_univ_three,r,s,t,l] <;>
    first | ring1 | linear_combination d

theorem inverse (A : M) (d : det A = 1) (u : mult A (dagger A) = one) :
    cof A = conj (tr A) := by
  have v : mult (adj A) (mult A (dagger A)) = mult (mult (adj A) A) (dagger A) := by
    funext i j;simp [mult,Fin.sum_univ_three];ring
  rw [u,invert A d] at v
  have z : adj A = dagger A := by
    funext i j
    simpa [mult,one] using congrFun (congrFun v i) j
  rw [cof_eq,z]
  simp [tr,dagger]
#print axioms inverse

end
end Klein.Stability.Symmetry.Canonical

