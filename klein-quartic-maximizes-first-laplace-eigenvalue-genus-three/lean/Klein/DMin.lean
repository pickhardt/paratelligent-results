import DCut
import DSplit

/-! A position along a minimizing path. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

theorem cut_leg (p : Marking) {x y r} (h : (net p).leg x y r) : (net p).Cut x y r := by
  change Leg (width p) (shift p) _ _ _ at h
  cases h with
  | seam => exact Net.cut_free ((net p).identify (.seam ..))
  | stitch i b c s t h => exact Net.cut_free (cuffs p i b c s t h)
  | inside v b x y =>
    intro t ht le
    obtain ⟨z,h,k⟩ := tile_split (width_pos p (edgeAt v 0)) (width_pos p (edgeAt v 1))
      (width_pos p (edgeAt v 2)) x y t ht le
    exact ⟨place p v b z,((net p).realized (.inside ..)).trans h,
      ((net p).realized (.inside ..)).trans k⟩

theorem glued_split (p : Marking) (x y : Glued p) (t : ℝ) (ht : 0 ≤ t) (h : t ≤ dist x y) :
    ∃ z, dist x z ≤ t ∧ dist z y ≤ dist x y - t :=
  Net.cut_space (N:=net p) (cut_leg p) x y t ht h

#print axioms glued_split
end
end Klein.Hexagonal
