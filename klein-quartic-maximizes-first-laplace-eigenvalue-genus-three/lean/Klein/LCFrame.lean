import LCChains

/-! # The actual two tangent rays as a basis of the Klein chart

The parameter at an intersection is unique in the half-open periods.
The determinant in an oriented chart calculates its integral sign. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Cycles
variable (a : Cycles l)
theorem sign {i j : ℕ} (h : a.surface.meet i j = 1) {p : V}
    (u : p ∈ a.toFamily.hits i j) : 0 < (intersection (a.v i) (a.v j) : ℝ) *
      det (a.tangent i p.1) (a.tangent j p.2) := by
  rw [a.card] at h
  obtain ⟨q,k⟩ := Finset.card_eq_one.mp h
  have z := a.toFamily.mem.mpr u
  rw [k,mem_singleton] at z
  subst q
  rw [← a.poincare,k,sum_singleton,Family.sign]
  have g := a.transverse i j u.1 _ _ u.2.2.2
  split
  · norm_num; assumption
  · norm_num
    exact lt_of_le_of_ne (le_of_not_gt ‹_›) g

def liftPoint (z : V) : Space :=
  let k := 1/√(1-dot z z)
  (k,k*z.1,k*z.2)

def axes (u v : V) (r t : ℝ) : V := (r*u.1+t*v.1,r*u.2+t*v.2)

theorem metric {u v : V} (p : unit u) (q : unit v) (r t : ℝ) :
    dot (axes u v r t) (axes u v r t) = r^2 + 2*dot u v*r*t + t^2 := by
  unfold unit at p q
  simp only [dot,axes] at *
  linear_combination r^2*p + t^2*q

theorem hyper {z : V} (h : dot z z < 1) : upper (liftPoint z) := by
  have d : 0 < 1-dot z z := by linarith
  have e : (1/√(1-dot z z))^2*(1-dot z z) = 1 := by
    rw [div_pow,one_pow,Real.sq_sqrt d.le,one_div,inv_mul_cancel₀ d.ne']
  refine ⟨?_,by simp only [liftPoint];positivity⟩
  simp only [liftPoint,lor,dot] at *
  linear_combination e

def cross (i j : ℕ) : V := if h : (a.toFamily.pairs i j).Nonempty then h.choose else 0

def chart (i j : ℕ) : Chart a.surface :=
  let p := a.cross i j
  let u := a.tangent i p.1
  let v := a.tangent j p.2
  { project := fun r t => a.proj (a.path i p.1) (liftPoint (axes u v r t))
    slope := dot u v
    bound := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (dot_bound (a.speed i p.1) (a.speed j p.2)) 2 }

theorem inside {i j : ℕ} {r t : ℝ} (h : (a.chart i j).disk r t) :
    upper (liftPoint (axes (a.tangent i (a.cross i j).1) (a.tangent j (a.cross i j).2) r t)) := by
  apply hyper
  rw [metric (a.speed i _) (a.speed j _)]
  exact h

theorem center {i j : ℕ} (h : a.surface.meet i j = 1) :
    a.cross i j ∈ a.toFamily.hits i j := by
  rw [a.card] at h
  have u := card_pos.mp (show 0 < (a.toFamily.pairs i j).card by omega)
  rw [cross,dif_pos u]
  exact a.toFamily.mem.mp u.choose_spec

#print axioms center
#print axioms sign
end Cycles

end Lifted
end
end Klein.Primitive
