import NRWords
/-! Newton identities in dimension three and the action on quadrics. -/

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

abbrev M := Fin 3 → Fin 3 → ℂ
def mult (A B : M) : M := fun i j => ∑ k, A i k * B k j
def tr (A : M) := A 0 0 + A 1 1 + A 2 2
def cof (A : M) := A 0 0 * A 1 1 + A 1 1 * A 2 2 + A 2 2 * A 0 0 -
    A 0 1*A 1 0 - A 1 2*A 2 1 - A 2 0*A 0 2
def det (A : M) := A 0 0 * (A 1 1*A 2 2 - A 1 2*A 2 1) -
  A 0 1 * (A 1 0*A 2 2 - A 1 2*A 2 0) + A 0 2 * (A 1 0*A 2 1 - A 1 1*A 2 0)

def mono (k : Fin 6) : Fin 3 × Fin 3 :=
  ![(0,0),(1,1),(2,2),(0,1),(1,2),(0,2)] k

def quad (A : M) (k m : Fin 6) :=
  let u := mono k
  let v := mono m
  A u.1 v.1 * A u.2 v.2 + if v.1 = v.2 then 0 else A u.1 v.2 * A u.2 v.1

theorem rotate (A B : M) : tr (mult A B) = tr (mult B A) := by
  simp [tr,mult,Fin.sum_univ_three]
  ring

theorem double (A : M) : tr (mult A A) = tr A ^ 2 - 2 * cof A := by
  simp [tr,mult,cof,Fin.sum_univ_three]
  ring
theorem triple (A : M) :
    tr (mult (mult A A) A) = tr A ^ 3 - 3 * tr A * cof A + 3 * det A := by
  simp [tr,mult,cof,det,Fin.sum_univ_three]
  ring

theorem sym2 (A : M) : (∑ k, quad A k k) = tr A ^ 2 - cof A := by
  simp [Fin.sum_univ_succ,quad,mono,tr,cof]
  ring
#print axioms sym2

end
end Klein.Stability.Symmetry.Canonical

