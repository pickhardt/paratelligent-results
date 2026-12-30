import NRFaithful
/-! Determinants of the three-dimensional action are multiplicative. -/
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

theorem det_mult (A B : M) : det (mult A B) = det A * det B := by
  simp only [det,mult,Fin.sum_univ_three]
  ring

theorem det_one : det one = 1 := by
  simp +decide [det,one]

theorem mult_one_right (A : M) : mult A one = A := by
  funext i j
  simp [mult,one]

theorem mult_one_left (A : M) : mult one A = A := by
  funext i j
  simp [mult,one]

theorem assoc_mult (A B C : M) : mult A (mult B C) = mult (mult A B) C := by
  funext i j
  simp [mult,Fin.sum_univ_three]
  ring

theorem cancel_right {A B C : M} (u : mult C (dagger C) = one)
    (eq : mult A C = mult B C) : A = B := by
  have p := congrArg (fun z => mult z (dagger C)) eq
  simpa only [← assoc_mult,u,mult_one_right] using p

theorem det_nonzero {A : M} (u : mult A (dagger A) = one) : det A ≠ 0 := by
  intro h
  have e := congrArg det u
  rw [det_mult,h,zero_mul,det_one] at e
  exact zero_ne_one e

#print axioms det_mult
end
end Klein.Stability.Symmetry.Canonical
