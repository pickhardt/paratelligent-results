import RadialCutoff
import Mathlib.Data.Real.Pi.Bounds

/-! The weighted radial residual and the two commutator costs. -/
namespace Bolza
noncomputable section

def glueError (D G : ℝ) : ℝ := 0.0000000001 + 10000*|D| + 200*|G|

namespace Radial
set_option maxHeartbeats 1500000

def Family.error (t : Family) (z : ℂ) := envelope t.idx t.entries z

theorem Family.error_nonneg (t : Family) (z : ℂ) : 0 ≤ t.error z := by
  unfold error envelope
  apply List.sum_nonneg
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact abs_nonneg _

namespace Chart
variable (c : Chart) (t : Family)

def blend := (t.error c.p + weight c.q * t.error c.q + weight c.r * t.error c.r)*c.inv

theorem blend_bound : 0 ≤ c.blend t ∧ c.blend t ≤ 0.0000000001 := by
  have a := (raw _ c.hq).1
  have b := (raw _ c.hr).1
  have h : 0 < 1 + c.total := by unfold total; positivity
  have p : t.error c.p ≤ 0.0000000001 := t.tile_bound _ (by linarith [c.hp])
  have q : t.error c.q ≤ 0.0000000001 := t.tile_bound _ c.hq
  have r : t.error c.r ≤ 0.0000000001 := t.tile_bound _ c.hr
  unfold blend inv
  rw [← div_eq_mul_inv,div_le_iff₀ h]
  constructor
  · have := t.error_nonneg c.p
    have := t.error_nonneg c.q
    have := t.error_nonneg c.r
    positivity
  · unfold total
    linarith only [p,mul_le_mul_of_nonneg_left q a,mul_le_mul_of_nonneg_left r b]

def estimate (D G : ℝ) := c.blend t + c.lapCost*|D| + 2*c.gradCost*|G|

theorem estimate_sq (D G : ℝ) : 4*Real.pi*(c.estimate t D G)^2 ≤ 4*3.1416*(glueError D G)^2 := by
  obtain ⟨l,h,g,k⟩ := costs c
  obtain ⟨b,p⟩ := blend_bound c t
  have e : 0 ≤ c.estimate t D G := by unfold estimate; positivity
  have u : c.estimate t D G ≤ glueError D G := by
    unfold estimate glueError
    linarith only [p,mul_le_mul_of_nonneg_right h (abs_nonneg D),mul_le_mul_of_nonneg_right k (abs_nonneg G)]
  have := Real.pi_lt_d4.le
  gcongr

#print axioms estimate_sq
end Chart
end Radial
end
end Bolza
