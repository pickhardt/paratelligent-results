import AMetric

/-! The full closed tube is embedded modulo the cyclic subgroup. -/
namespace Klein.Core.Cylinder
open Real Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def vertical (s : ℝ) : SL(2,ℝ) :=
  ⟨!![exp (s/2), 0; 0, exp (-s/2)], by
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one, empty_val', zero_mul,
      sub_zero, ← exp_add]
    rw [show s/2 + -s/2 = 0 by ring, exp_zero]⟩

theorem vertical_add (s t : ℝ) : vertical (s+t) = vertical s * vertical t := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vertical, Matrix.mul_apply, Fin.sum_univ_two, add_div, neg_add, exp_add]
  ring

theorem vertical_zero : vertical 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vertical]

theorem vertical_inv (s : ℝ) : vertical (-s) = (vertical s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← vertical_add, neg_add_cancel, vertical_zero]

theorem vertical_mem {Γ : Subgroup SL(2,ℝ)} {L : ℝ} (base : vertical L ∈ Γ) (n : ℤ) :
    vertical ((n:ℝ)*L) ∈ Γ := by
  induction n using Int.induction_on with
  | hz => simpa only [Int.cast_zero, zero_mul, vertical_zero] using Γ.one_mem
  | hp k ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, vertical_add]
    exact Γ.mul_mem ih base
  | hn k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg,
      vertical_add, vertical_inv]
    exact Γ.mul_mem ih (Γ.inv_mem base)

/-- The systole bound in a group containing either or both lifts of an isometry. -/
def Systolic (Γ : Subgroup SL(2,ℝ)) : Prop :=
  ∀ g ∈ Γ, (∀ w : ℍ, g • w = w) ∨
    2 * cosh (3.92932 / 2) ≤ |g 0 0 + g 1 1|

def Tube (y : ℍ) : Prop := ∃ z : ℍ, z.re = 0 ∧ dist y z ≤ 1.48

theorem embedded {L : ℝ} {x : Box.Point} (ref : Box.Reference L x)
    {Γ : Subgroup SL(2,ℝ)} (sys : Systolic Γ) (base : vertical L ∈ Γ)
    {g : SL(2,ℝ)} (hg : g ∈ Γ) {y : ℍ} (p : Tube y) (q : Tube (g • y)) :
    ∃ n : ℤ, ∀ v : ℍ, g • v = vertical ((n:ℝ)*L) • v := by
  obtain ⟨w, hw, dw⟩ := p
  obtain ⟨z, hz, dz⟩ := q
  by_contra e
  have cap : dist z (g • w) ≤ 2 * 1.48 := by
    have h := dist_triangle z (g • y) (g • w)
    rw [dist_smul, dist_comm z (g • y)] at h
    linarith only [h, dz, dw]
  apply (not_lt.mpr cap)
  apply separate ref g _ hz hw
  intro n
  rcases sys _ (Γ.mul_mem hg (vertical_mem base n)) with u | b
  · exfalso
    apply e
    refine ⟨-n, fun v => ?_⟩
    have k := u (vertical ((-(n:ℝ))*L) • v)
    rw [MulAction.mul_smul, ← MulAction.mul_smul (vertical _) (vertical _), ← vertical_add, neg_mul, add_neg_cancel,
      vertical_zero, one_smul] at k
    rw [Int.cast_neg, neg_mul]
    exact k
  · simpa [vertical, Matrix.mul_apply, Fin.sum_univ_two, neg_mul] using b

#print axioms embedded
end
end Klein.Core.Cylinder
