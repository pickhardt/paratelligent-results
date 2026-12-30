import QSMatrix
import QSPaths
/-! A nontrivial unitary action suffices. Across a commutator edge the
determinant of the endpoint is one and a trivial image propagates. -/
namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5800000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

structure Action where
  A : Column.G → M
  identity : A E0 = one
  action : ∀ u ∈ group, ∀ v ∈ group, u.sign = true → v.sign = true →
    A (u.times v) = mult (A u) (A v)
  unitary : ∀ u ∈ group, u.sign = true → mult (A u) (dagger (A u)) = one
  nontrivial : ∃ u ∈ group, u.sign = true ∧ A u ≠ one

namespace Action
open Paths
variable (a : Action) {x z : Column.G}

theorem along (e : Arrow x z) :
    det (a.A z) = 1 ∧ (a.A x = one → a.A z = one) := by
  obtain ⟨mx,sx,mz,sz,y,my,sy,st,eq⟩ := e
  have p := congrArg a.A eq
  have mt := Projective.times_mem y x my mx
  rw [a.action _ mx _ my sx sy,a.action _ mz _ mt sz st,a.action _ my _ mx sy sx] at p
  have u := a.unitary _ my sy
  constructor
  · have d := congrArg det p
    simp only [det_mult] at d
    apply mul_right_cancel₀ (mul_ne_zero (det_nonzero u) (det_nonzero (a.unitary _ mx sx)))
    rw [one_mul,← d,mul_comm]
  · intro v
    rw [v,mult_one_right,mult_one_left] at p
    exact cancel_right u (p.symm.trans (mult_one_left _).symm)

theorem determinant (x : Column.G) (mx : x ∈ group) (sx : x.sign = true) :
    det (a.A x) = 1 := by
  by_cases eq : x = E0
  · rw [eq,a.identity,det_one]
  obtain ⟨y,_,q⟩ := (linked mx sx eq).1
  exact (a.along q).1

theorem faithful (x : Column.G) (mx : x ∈ group) (sx : x.sign = true)
    (e : a.A x = one) : x = E0 := by
  by_contra n
  obtain ⟨z,mz,sz,b⟩ := a.nontrivial
  have k : z ≠ E0 := fun h => b ((congrArg a.A h).trans a.identity)
  obtain ⟨_,p,q⟩ := (linked mx sx n).2
  obtain ⟨_,r,s⟩ := (linked mz sz k).1
  exact b ((a.along s).2 ((a.along r).2 ((a.along q).2 ((a.along p).2 e))))

def special : Special where
  A := a.A
  identity := a.identity
  faithful := a.faithful
  action := a.action
  determinant := a.determinant
  unitary := a.unitary
#print axioms special
end Action
end
end Klein.Stability.Symmetry.Canonical
