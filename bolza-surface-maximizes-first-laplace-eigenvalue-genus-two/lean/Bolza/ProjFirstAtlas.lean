import ProjFirstBlend
import GeoDiskRadius

/-! # The inverse coordinates of the six weighted disks

The edge of the larger embedded disk is outside the support of the
quintic cutoff. The inverse coordinates agree with the extension by
one used in the scalar partition of unity. -/
namespace Bolza.Quasi.Mirrors.BlendAtlas
open MeasureTheory Lens Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (a : Frame μ) (C : ℂ → X)

open Classical in
def coord (j : Fin 6) (x : X) : ℂ :=
  if h : ∃ z ∈ PeriodDisk.patch, a.act (Flag.head j) (C z) = x then h.choose else 1

private theorem act_injective (w : Word) : Function.Injective (a.act w) := by
  induction w with
  | nil => exact Function.injective_id
  | cons i w ih => exact (a.g i).injective.comp ih

private theorem cutoff_zero {r : ℝ} (h : 0.23 ≤ r) : capped r = 0 := by
  have t : 1 ≤ (r-0.17)/0.06 := (le_div_iff₀ (by norm_num)).mpr (by linarith only [h])
  rw [capped,min_eq_left t,max_eq_right zero_le_one]
  norm_num [Radial.quintic]

theorem ofEmbedded (rel : Relations (a.g 0) (a.g 1) (a.g 2))
    (flip : ∀ z, ‖z‖ < 1 → a.g 0 (C z) = C (star z))
    (rot : ∀ z, ‖z‖ < 1 → a.g 1 (C z) = C (spin z))
    (embed : InjOn C PeriodDisk.patch) : BlendAtlas a C (coord a C) := by
  refine ⟨rel,flip,rot,?_,?_⟩
  · intro j z hz
    have m : z ∈ PeriodDisk.patch := by
      rw [PeriodDisk.patch,mem_closedBall,dist_zero_right]
      nlinarith [PeriodDisk.radius_pos,PeriodDisk.radius_sq]
    have s : ∃ w ∈ PeriodDisk.patch, a.act (Flag.head j) (C w) =
        a.act (Flag.head j) (C z) := ⟨z,m,rfl⟩
    rw [coord,dif_pos s]
    exact embed s.choose_spec.1 m (act_injective a _ s.choose_spec.2)
  · intro j x h
    have low : ‖coord a C j x‖^2 ≤ 0.23 := le_of_not_gt fun k => h (cutoff_zero k.le)
    unfold coord at low
    split at low
    next e => exact ⟨e.choose,low,e.choose_spec.2⟩
    next => norm_num at low

#print axioms ofEmbedded
end
end Bolza.Quasi.Mirrors.BlendAtlas
