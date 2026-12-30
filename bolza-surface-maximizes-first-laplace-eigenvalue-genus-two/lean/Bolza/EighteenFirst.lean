import EighteenFirstMatrix
import TrialComparison

/-! # A two-coordinate test for the first branch

One of the three signed entries has absolute value at least
|c| |v| / √3. Choosing two modes with opposite or equal signs attains
minus the absolute value of that entry. This gives the required slope
without choosing an eigenbasis of the perturbed quadratic form. -/

namespace Bolza.First
noncomputable section
set_option maxHeartbeats 3000000

/-- The negative of the root mean square of the three entries. -/
def slope (c x : ℝ) := -Real.sqrt ((c*x)^2/3)

theorem slope_sq (c x : ℝ) : 3*slope c x^2 = (c*x)^2 := by
  rw [slope,neg_sq,Real.sq_sqrt (by positivity)]
  ring

theorem slope_nonpos (c x : ℝ) : slope c x ≤ 0 :=
  neg_nonpos.mpr (Real.sqrt_nonneg _)

private theorem pair {a d : ℝ} (ha : a ≤ 0) (hd : a^2 ≤ d^2) :
    ∃ r s : ℝ, r^2+s^2 = 1 ∧ 2*(d*r*s) ≤ a := by
  let r := Real.sqrt (1/2)
  have hr : r^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have h : -|d| ≤ a := by
    have ja : |a| ≤ |d| := sq_le_sq.mp hd
    rw [abs_of_nonpos ha] at ja
    linarith
  rcases le_total d 0 with neg | pos
  · rw [abs_of_nonpos neg] at h
    refine ⟨r,r,by linarith,?_⟩
    linarith only [h,congrArg (d * ·) hr]
  · rw [abs_of_nonneg pos] at h
    refine ⟨r,-r,by linarith,?_⟩
    linarith only [h,congrArg (d * ·) hr]

namespace Compression
variable {c x target lam t : ℝ} (D : Compression c)

/-- A real unit vector in the unperturbed first eigenspace with at most
two nonzero coefficients has first variation at most the slope. -/
theorem direction (v w : V) (hx : x^2 = sq v) :
    ∃ u : V, sq u = 1 ∧ D.eval v w u ≤ slope c x := by
  have a := slope_sq c x
  rw [mul_pow,hx,sq] at a
  have neg := slope_nonpos c x
  by_cases h : slope c x ^ 2 ≤ (c*v 0)^2
  · obtain ⟨r,s,unit,lt⟩ := pair neg h
    refine ⟨Quad.vec 0 r s,?_,?_⟩
    · simpa [sq] using unit
    · rw [D.formula]
      simpa using lt
  by_cases j : slope c x ^ 2 ≤ (-c*v 1)^2
  · obtain ⟨r,s,unit,lt⟩ := pair neg j
    refine ⟨Quad.vec s 0 r,?_,?_⟩
    · simpa [sq,add_comm] using unit
    · rw [D.formula]
      simpa using lt
  have k : slope c x ^ 2 ≤ (c*v 2)^2 := by linarith only [a,h,j]
  obtain ⟨r,s,unit,lt⟩ := pair neg k
  refine ⟨Quad.vec r s 0,?_,?_⟩
  · simpa [sq] using unit
  · rw [D.formula]
    simpa using lt

/-- The legacy scalar comparison only requires a traceless ordered
triple with the correct squared norm and a bound on the energy excess.
We use the extremal comparison triple (a,a,-2a) here. Its entries need
not be the three eigenvalues of the compression. -/
theorem first (v w : V) (hx : x^2 = sq v) (ht : t ≤ 0.04)
    (trial : ∀ u : V, sq u = 1 → ∃ f : TrialForm target t 1,
      (f.E-lam-D.eval v w u)*(1-0.535*t) ≤ 2*0.287*lam*t^2) :
    Nonempty (FirstTrial target lam t x c) := by
  obtain ⟨u,unit,good⟩ := D.direction v w hx
  obtain ⟨f,k⟩ := trial u unit
  have a := slope_nonpos c x
  refine ⟨⟨f,slope c x,slope c x,-2*slope c x,c,c,-c,6*c^2,
    ⟨le_rfl,by linarith⟩,by ring,by ring,?_,?_,?_⟩⟩
  · exact le_of_eq (by ring)
  · linarith only [slope_sq c x]
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left good _) (by linarith only [ht])).trans k

#print axioms direction
#print axioms first
end Compression
end
end Bolza.First
