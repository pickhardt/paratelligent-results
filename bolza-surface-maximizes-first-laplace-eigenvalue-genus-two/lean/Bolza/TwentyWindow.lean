import NineteenBoundary
import NineteenJetCenter

/-! # Bounds for the two-sided quintic cutoff

A chart that is inactive on a whole neighborhood can be represented by
the constant value 1. Its weight and all coordinate derivatives vanish.
-/
namespace Bolza.Quasi.Surface
open Lens
noncomputable section

theorem cap_low {r : ℝ} (h : r ≤ 0.17) : capped r = 1 := by
  have t : min 1 ((r-0.17)/0.06) ≤ 0 :=
    min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))
  rw [capped,max_eq_left t]
  norm_num [Radial.quintic]

theorem cap_high {r : ℝ} (h : 0.23 ≤ r) : capped r = 0 := by
  have t : 1 ≤ (r-0.17)/0.06 := (le_div_iff₀ (by norm_num)).mpr (by linarith only [h])
  rw [capped,min_eq_left t,max_eq_right zero_le_one]
  norm_num [Radial.quintic]

theorem cap_nonneg (r : ℝ) : 0 ≤ capped r := by
  let t := max 0 (min 1 ((r-0.17)/0.06))
  have lo : 0 ≤ t := le_max_left _ _
  have hi : 0 ≤ 1-t := sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
  change 0 ≤ (1-t)^3 * (1+3*t+6*t^2)
  positivity

theorem dummy_map : Nonempty (DiskMap (fun _ : ℂ => (1:ℂ)) 1) := by
  exact ⟨⟨0,0,rfl,AtJet.constant _,AtJet.constant _,by simp,by simp,by simp⟩⟩

#print axioms cap_low
#print axioms cap_high
#print axioms cap_nonneg
#print axioms dummy_map
end
end Bolza.Quasi.Surface
