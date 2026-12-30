import HFMass
import Mathlib.Analysis.Complex.Basic

/-! # Point evaluation on the orbit of a harmonic differential

The normalized class of 168 orientation-preserving isometries acts
unitarily in complex dimension six. Schur's scalar commutant condition
is used on the covariance of one orbit. Computing its trace recovers
the constant 28. The point-evaluation estimate applies to a single
linear functional by testing on its conjugate coefficient vector.
-/
namespace Klein.Core
open Finset MeasureTheory Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open scoped ComplexConjugate

abbrev SixVector := Fin 6 → ℂ
def evaluate (v x : SixVector) := ∑ j, v j * x j
def sqSize (v : SixVector) := ∑ j, ‖v j‖^2

structure Orbit (t : ℝ) where
  col : Fin 168 → SixVector
  unitary : ∀ g, sqSize (col g) = t^2
  scalar : ∃ c : ℝ, ∀ j k, (∑ g, col g j * conj (col g k)) = if j = k then (c:ℂ) else 0

private theorem row_norm {v : SixVector} (h : ∀ x, ‖evaluate v x‖^2 ≤ 0.51^2 * sqSize x) :
    sqSize v ≤ 0.51^2 := by
  have q := h (fun j => conj (v j))
  have e : evaluate v (fun j => conj (v j)) = (sqSize v : ℂ) := by
    simp only [evaluate,sqSize,Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have s : sqSize (fun j => conj (v j)) = sqSize v := by simp [sqSize]
  rw [e,Complex.norm_real,Real.norm_eq_abs,sq_abs,s] at q
  by_contra! k
  linarith only [q,mul_lt_mul_of_pos_right k (show 0 < sqSize v by linarith only [k])]

namespace Orbit
variable {t : ℝ} (u : Orbit t)

theorem covariance (j k : Fin 6) :
    (∑ g, u.col g j * conj (u.col g k)) = if j = k then ((28*t^2:ℝ):ℂ) else 0 := by
  obtain ⟨c,e⟩ := u.scalar
  have a (i : Fin 6) : (∑ g, ‖u.col g i‖^2) = c := by
    apply Complex.ofReal_injective
    simpa only [if_pos rfl,Complex.ofReal_sum,Complex.mul_conj,Complex.normSq_eq_norm_sq] using e i i
  have b : ∑ i, ∑ g, ‖u.col g i‖^2 = ∑ g, sqSize (u.col g) := by rw [sum_comm];rfl
  simp only [a,u.unitary,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  norm_num at b
  have id : c = 28*t^2 := by linarith only [b]
  rw [e,id]

theorem orbit_sum (v : SixVector) :
    ∑ g, ‖evaluate v (u.col g)‖^2 = 28*t^2*sqSize v := by
  apply Complex.ofReal_injective
  have e (g : Fin 168) :
      ((‖evaluate v (u.col g)‖^2:ℝ):ℂ) =
      ∑ j, ∑ k, v j * conj (v k) * (u.col g j * conj (u.col g k)) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,evaluate,map_sum,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [map_mul]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [e]
  rw [sum_comm,Complex.ofReal_mul,sqSize,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp_rw [← mul_sum,u.covariance]
  simp [mul_ite,Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

theorem evaluation (v : SixVector) (h : ∀ x, ‖evaluate v x‖^2 ≤ 0.51^2 * sqSize x) :
    ∑ g, ‖evaluate v (u.col g)‖^2 ≤ 28*t^2*0.51^2 := by
  rw [u.orbit_sum]
  exact mul_le_mul_of_nonneg_left (row_norm h) (by positivity)

#print axioms evaluation
end Orbit
end
end Klein.Core
