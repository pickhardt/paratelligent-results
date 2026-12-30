import LFibres
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

theorem digit {i j : ℕ} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (e : (i:ℝ)+x=j+y) : i=j ∧ x=y := by
  have n : i=j := by
    rcases lt_trichotomy i j with l|l|l
    · have r : (i:ℝ)+1 ≤ j := by exact_mod_cast l
      linarith only [hx.2,hy.1,e,r]
    · exact l
    · have r : (j:ℝ)+1 ≤ i := by exact_mod_cast l
      linarith only [hx.1,hy.2,e,r]
  exact ⟨n,by rw [n] at e; exact add_left_cancel e⟩

theorem decode {r s : Bool} {i j : ℕ} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) (e : coord r i x = coord s j y) :
    i=j ∧ r=s ∧ x=y := by
  have z : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have q : (0:ℝ) ≤ j := Nat.cast_nonneg _
  cases r <;> cases s <;> norm_num [coord,sign,Axis.dist] at e ⊢
  · exact digit hx hy (by linarith)
  · linarith only [hx.1,hy.1,z,q,e]
  · linarith only [hx.1,hy.1,z,q,e]
  · exact digit hx hy (by linarith)

theorem extent (r : Bool) {i : ℕ} (hi : i ∈ Finset.range 15)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : coord r i x ∈ Icc (-2.5:ℝ) 2.5 := by
  have z : (i:ℝ) ≤ 14 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  cases r <;> norm_num [coord,Axis.dist,sign] <;> constructor <;>
    linarith only [z,hx.1,hx.2,Nat.cast_nonneg (α:=ℝ) i]

theorem arc {l : ℝ} (hl : 0 < l) {x y : ℝ} {i j : Fin 8}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1)
    (e : Fermi.t l i x = Fermi.t l j y) : i=j ∧ x=y := by
  have u := digit hx hy (mul_left_cancel₀ (show l/8 ≠ 0 by positivity) e)
  exact ⟨Fin.ext u.1,u.2⟩

theorem segment {l : ℝ} (hl : 0 < l) (j : Fin 8) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    Fermi.t l j x ∈ Icc (0:ℝ) l := by
  have z : (j.val:ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have q : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  refine ⟨mul_nonneg (by positivity) (add_nonneg q hx.1.le),?_⟩
  have k := mul_le_mul_of_nonneg_left (show (j.val:ℝ)+x ≤ 8 by linarith only [z,hx.2])
    (show 0 ≤ l/8 by positivity)
  unfold Fermi.t
  linarith only [k]

#print axioms decode

end Patches
end
end Klein.Spline.Deck
