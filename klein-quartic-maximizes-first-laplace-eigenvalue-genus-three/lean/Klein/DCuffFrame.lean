import DFrame

/-! # Arclength in cuff coordinates

The initial endpoint of a cuff is the common zero of the horizontal
and vertical coordinates. The measured edge length and the inside
inequality at this endpoint then fix the sign of the parametrization.
-/

namespace Klein.Hexagonal
open Real UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem axis_nonnegative {s : ℝ} (hs : 0 ≤ s) (p : UnitVector)
    (hy : p.y = 0) (hx : 0 ≤ p.x) (hd : dist p base = s) :
    p = east s base := by
  have ht : p.time = cosh s := by rw [← hd,cosh_dist,base_pair]
  have he : p.x^2 = sinh s ^ 2 := by
    have h := p.norm
    rw [ht,hy] at h
    linarith only [h,cosh_sq_sub_sinh_sq s]
  have k := (sq_eq_sq_iff_abs_eq_abs _ _).mp he
  rw [abs_of_nonneg hx,abs_of_nonneg (sinh_nonneg_iff.mpr hs)] at k
  apply equal_xy <;> simp [east,base,k,hy]

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem cuff_frame_rim (j : Fin 3) (s : ℝ) (hs : s ∈ Icc 0 (![a,b,c] j)) :
    cuffFrame a b c j (develop (tile a b c) (rim j (![a,b,c] j) s)) =
      east s base := by
  let i := 2 * (j.val : Fin 6)
  let L := ![a,b,c] j
  let F := cuffFrame a b c j
  let v := tile a b c
  let p := fun u => develop v (rim j L u)
  have hL : sideLength a b c i = L := by unfold i L; fin_cases j <;> rfl
  have hpos : 0 < L := hL ▸ side_pos ha hb hc i
  have hy (u : ℝ) : (F (p u)).y = 0 := by
    unfold F
    rw [cuff_frame_y]
    exact (support_develop_zero ha hb hc _ _).mpr (rim_liesOn j L u)
  have hx : (F (p 0)).x = 0 := by
    unfold F
    rw [cuff_frame_x ha hb hc]
    apply (support_develop_zero ha hb hc _ _).mpr
    change LiesOn (i-1) (rim j L 0)
    intro k _ h
    rw [sub_add_cancel] at h
    unfold i at h
    simp [rim,onEdge,Pi.single_eq_of_ne h]
  have h0 : F (p 0) = base := equal_xy hx (hy 0)
  refine axis_nonnegative hs.1 _ (hy s) ?_ ?_
  · rw [cuff_frame_x ha hb hc]
    exact support_develop_nonneg ha hb hc _ _
  · change dist (F (p s)) base = s
    rw [← h0,F.dist_eq]
    have he : pair (v i) (v (i+1)) = cosh L := by
      unfold v
      rw [edge_pair ha hb hc,hL]
    unfold p
    rw [plane_dist,← chord_develop]
    change chordCost v (arcPoint i L s) (arcPoint i L 0) = s
    rw [arc_cost hpos he hs (left_mem_Icc.mpr hpos.le),sub_zero,abs_of_nonneg hs.1]

theorem cuff_frame (j : Fin 3) :
    ∃ F : UnitVector ≃ᵢ UnitVector,
      (∀ s ∈ Set.Icc 0 (![a,b,c] j),
        F (develop (tile a b c) (rim j (![a,b,c] j) s)) = UnitVector.east s UnitVector.base) ∧
      ∀ q, (F q).y = support a b c (2 * (j.val : Fin 6)) q :=
  ⟨cuffFrame a b c j,cuff_frame_rim ha hb hc j,cuff_frame_y a b c j⟩

#print axioms cuff_frame
end
end Klein.Hexagonal
