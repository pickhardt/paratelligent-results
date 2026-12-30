import NRUnitary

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

theorem maximal (A : M) (u : mult A (dagger A) = one) (z : tr A = 3) : A = one := by
  have h (i : Fin 3) : (∑ j, ‖A i j‖^2) = 1 := by
    have e := congrArg Complex.re (congrFun (congrFun u i) i)
    simp [mult,dagger,one,Complex.re_sum,Complex.mul_re] at e
    simpa [Complex.sq_norm,Complex.normSq_apply] using e
  have d (i j : Fin 3) : ‖A i j - one i j‖^2 =
      ‖A i j‖^2 + (if j=i then 1 - 2*(A i i).re else 0) := by
    by_cases e : j=i
    · subst j
      simp [one,Complex.sq_norm,Complex.normSq_apply];ring
    · simp [one,e,Ne.symm e]
  have t : (∑ i, ∑ j, ‖A i j - one i j‖^2) = 0 := by
    simp only [d,sum_add_distrib,h,sum_ite_eq',mem_univ,if_true]
    have y := congrArg Complex.re z
    simp [tr] at y
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    linarith
  funext i j
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp t i (mem_univ i)
  have v := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp e j (mem_univ j)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp v))

structure Special where
  A : Column.G → M
  identity : A E0 = one
  faithful : ∀ u ∈ group, u.sign = true → A u = one → u = E0
  action : ∀ u ∈ group, ∀ v ∈ group, u.sign = true → v.sign = true →
    A (u.times v) = mult (A u) (A v)
  determinant : ∀ u ∈ group, u.sign = true → det (A u) = 1
  unitary : ∀ u ∈ group, u.sign = true → mult (A u) (dagger (A u)) = one

def Special.system (c : Special) : System where
  A := c.A
  identity := by rw [c.identity];simp [one,tr];norm_num
  faithful u h s z := c.faithful u h s (maximal _ (c.unitary u h s) z)
  action := c.action
  determinant := c.determinant
  inverse u h s := inverse _ (c.determinant u h s) (c.unitary u h s)
#print axioms Special.system

end
end Klein.Stability.Symmetry.Canonical

