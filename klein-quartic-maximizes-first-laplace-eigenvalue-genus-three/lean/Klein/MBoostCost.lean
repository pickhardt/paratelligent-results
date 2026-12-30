import MLength
import MGSurvey
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Symmetric cost of two seams joined by a cuff displacement -/
namespace Klein.CuffCost
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

def Seam (h a : ℝ) : Prop :=
  ∃ b c : ℝ, 1.96466 ≤ b ∧ b ≤ 2.095 ∧ 1.96466 ≤ c ∧
    cosh a = (cosh h * cosh b + cosh c) / (sinh h * sinh b)


theorem Seam.ofPeripheral {h b c a : ℝ} (h₀ : 1.96466 ≤ h) (b₀ : 1.96466 ≤ b)
    (b₁ : b ≤ 2.095) (c₀ : 1.96466 ≤ c)
    (p : Pants.Weave.Development.Peripheral h b c a) : Seam h a := by
  have pos : 0 < sinh h * sinh b :=
    mul_pos (sinh_pos_iff.mpr (by linarith)) (sinh_pos_iff.mpr (by linarith))
  exact ⟨b,c,b₀,b₁,c₀,(eq_div_iff pos.ne').mpr (Pants.Weave.Development.hex p)⟩

theorem Seam.ofReversePeripheral {h b c a : ℝ} (h₀ : 1.96466 ≤ h) (b₀ : 1.96466 ≤ b)
    (b₁ : b ≤ 2.095) (c₀ : 1.96466 ≤ c)
    (p : Pants.Weave.Development.Peripheral b h c a) : Seam h a := by
  have pos : 0 < sinh h * sinh b :=
    mul_pos (sinh_pos_iff.mpr (by linarith)) (sinh_pos_iff.mpr (by linarith))
  refine ⟨b,c,b₀,b₁,c₀,(eq_div_iff pos.ne').mpr ?_⟩
  rw [mul_comm (sinh h),mul_comm (cosh h)]
  exact Pants.Weave.Development.hex p

/-- The perpendicular projection attains the lower envelope over the
second endpoint. This recovers the one-sided bound directly from arc. -/
theorem Seam.project {h a r x : ℝ} (h₀ : 1.96466 ≤ h) (h₁ : h ≤ 2.095)
    (a₀ : 0 ≤ a) (A : Seam h a) (le : sinh a * cosh x ≤ sinh r) :
    1.0475 + |x| / 2 - h / 4 ≤ r := by
  let s := arsinh (sinh a * cosh x)
  have hs : sinh s = sinh a * cosh x := sinh_arsinh _
  have pos : 0 ≤ s := arsinh_nonneg_iff.mpr
    (mul_nonneg (sinh_nonneg_iff.mpr a₀) (cosh_pos x).le)
  let y := arsinh (sinh x / cosh s)
  have sy : sinh y * cosh s = sinh x := by
    rw [show sinh y = sinh x / cosh s from sinh_arsinh _,div_mul_cancel₀ _ (cosh_pos _).ne']
  have cy : cosh y * cosh s = cosh a * cosh x := by
    have squares : (cosh y * cosh s)^2 = (cosh a * cosh x)^2 := by
      rw [mul_pow,cosh_sq y,add_mul,← mul_pow,sy,cosh_sq s,hs,mul_pow,mul_pow,cosh_sq a,cosh_sq x]
      ring
    exact le_antisymm (le_of_sq_le_sq squares.le (mul_pos (cosh_pos _) (cosh_pos _)).le)
      (le_of_sq_le_sq squares.ge (mul_pos (cosh_pos _) (cosh_pos _)).le)
  obtain ⟨b,c,b₀,b₁,c₀,e⟩ := A
  apply le_trans (arc (y:=y) (x:=x) h₀ h₁ b₀ b₁ c₀ pos _)
  · exact sinh_le_sinh.mp (hs.le.trans le)
  · rw [← e,← cy,← sy]
    linear_combination -cosh s * cosh_sq_sub_sinh_sq y

/-- A symmetric pair of boosts dominates two copies of the projection
for the shorter seam, each with half the given displacement. -/
theorem boost {h a b r w : ℝ} (h₀ : 1.96466 ≤ h) (h₁ : h ≤ 2.095)
    (a₀ : 0 ≤ a) (b₀ : 0 ≤ b) (A : Seam h a) (B : Seam h b)
    (r₀ : 0 ≤ r)
    (eq : 1 + 2 * (sinh r)^2 = cosh a * cosh b + sinh a * sinh b * cosh w) :
    1.0475 + |w| / 4 - h / 4 ≤ r := by
  have m₀ := le_min a₀ b₀
  have M : Seam h (min a b) := by
    rcases le_total a b with d|d
    · rwa [min_eq_left d]
    · rwa [min_eq_right d]
  have sq : sinh (min a b)^2 ≤ sinh a * sinh b := by
    rw [pow_two]
    exact mul_le_mul (sinh_le_sinh.mpr (min_le_left _ _))
      (sinh_le_sinh.mpr (min_le_right _ _)) (sinh_nonneg_iff.mpr m₀)
      (sinh_nonneg_iff.mpr a₀)
  have split : 1 + cosh w = 2 * cosh (w/2)^2 := by
    have e := cosh_two_mul (w/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sinh_sq] at e
    linarith
  have cost : sinh (min a b)*cosh (w/2) ≤ sinh r := by
    apply le_of_sq_le_sq _ (sinh_nonneg_iff.mpr r₀)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right sq (sq_nonneg _)).trans
    have t := one_le_cosh (a-b)
    rw [cosh_sub] at t
    have u := congrArg (fun v : ℝ => sinh a * sinh b * v) split
    dsimp only at u
    linarith only [eq,t,u]
  have d := M.project h₀ h₁ m₀ cost
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at d
  linarith only [d]

#print axioms boost
#print axioms Seam.ofPeripheral
#print axioms Seam.ofReversePeripheral
end
end Klein.CuffCost
