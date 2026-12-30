import ETable
import ECap
import EChord
import EStrand

/-! # Realizing the crossing table by short strands

The level determines two adjacent multiples of the midpoint step.
Reversing their order has no effect on the hyperbolic chord formula.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

def len (n : ℕ) := (n:ℝ)*scale
def enter (j : Fin 3) (r : Rod) := rim j (4*scale) (4*scale - len r.start)
def leave (j : Fin 3) (r : Rod) := rim (j+1) (4*scale) (len r.stop)

theorem len_mem {n : ℕ} (h : n ≤ 4) : len n ∈ Icc 0 (4*scale) :=
  ⟨mul_nonneg (Nat.cast_nonneg _) scale_pos.le,
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) scale_pos.le⟩

theorem start_mem (r : Rod) : len r.start ∈ Icc 0 (4*scale) := by
  apply len_mem
  unfold Rod.start
  split <;> omega

theorem enter_mem (r : Rod) : 4*scale - len r.start ∈ Set.Icc 0 (4*scale) :=
  ⟨sub_nonneg.mpr (start_mem r).2,sub_le_self _ (start_mem r).1⟩

theorem leave_mem (r : Rod) : len r.stop ∈ Set.Icc 0 (4*scale) := by
  apply len_mem
  unfold Rod.stop
  split <;> omega

theorem rod_cap (j : Fin 3) (r : Rod) :
    chordCost (tile (4*scale) (4*scale) (4*scale)) (enter j r) (leave j r) ≤
      (r.cents:ℝ)/100 := by
  have cost := side_cost (4*scale) (mul_pos (by norm_num) scale_pos) j
    (len r.start) (len r.stop) (start_mem r) (leave_mem r)
  have cents : (r.cents:ℝ)/100 = if r.level.val = 2 then 1.55 else 1.18 := by
    unfold Rod.cents
    split <;> norm_num
  rw [cents]
  refine price_cap r.level.val r.level.isLt _ (cost_ge _ _ _) ?_
  unfold enter leave
  rw [cost]
  cases h : r.rev <;>
    simp only [Rod.start,Rod.stop,h,Bool.false_eq_true,if_false,if_true,len,
      Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,Klein.Pants.seam]
  ring

theorem short_rod (p : Marking) (hw : ∀ i, width p i = 4*scale) (A : Port) (r : Rod) :
    ∃ a : Strand (Glued p), a.run 0 = place p A.1 (!r.pos) (enter A.2 r) ∧
      a.run 1 = place p A.1 (!r.pos) (leave A.2 r) ∧ a.cost ≤ (r.cents:ℝ)/100 ∧
      ∀ t, ∃ z, a.run t = place p A.1 (!r.pos) z := by
  obtain ⟨a,h,k,c,f⟩ := tile_strand p A.1 (!r.pos) (enter A.2 r) (leave A.2 r)
  refine ⟨a,h,k,?_,f⟩
  rw [c,corners,hw,hw,hw]
  exact rod_cap A.2 r

#print axioms short_rod
end
end Klein.Hexagonal.KleinMap
