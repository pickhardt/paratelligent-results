import DCuffFrame
import DSide

/-! # Centering the coordinates at an arbitrary point of a cuff

The two adjacent sides lie in the planes of horizontal coordinate
zero at the two ends of the cuff. A small ball at an interior point
therefore sees a half-plane, and a ball at an endpoint sees a quadrant.
-/

namespace Klein.Hexagonal
open Real UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

theorem incident_cases {i j : Fin 6} {x : Hull} (hi : LiesOn i x) (hj : LiesOn j x) :
    j = i ∨ j = i-1 ∨ j = i+1 := by
  have h : ∃ k : Fin 6, x.val k ≠ 0 := by
    by_contra! ha
    have hs := x.property.2
    simp [ha] at hs
  obtain ⟨k,hk⟩ := h
  have result : ∀ i j k : Fin 6, (k = i ∨ k = i+1) → (k = j ∨ k = j+1) →
      j = i ∨ j = i-1 ∨ j = i+1 := by decide
  exact result i j k (hi.index hk) (hj.index hk)

def centerFrame (a b c : ℝ) (j : Fin 3) (s : ℝ) : UnitVector ≃ᵢ UnitVector :=
  (cuffFrame a b c j).trans (shiftEast (-s))

theorem centerFrame_y (a b c : ℝ) (j : Fin 3) (s : ℝ) (p : UnitVector) :
    (centerFrame a b c j s p).y = support a b c (2 * (j.val : Fin 6)) p :=
  cuff_frame_y a b c j p

theorem centerFrame_last (a b c : ℝ) (j : Fin 3) (p : UnitVector) :
    -(centerFrame a b c j (![a,b,c] j) p).x =
      support a b c (2 * (j.val : Fin 6) + 1) p := by
  rw [← cuff_frame_end]
  change -(east (-(![a,b,c] j)) (cuffFrame a b c j p)).x = _
  simp only [east,west,cosh_neg,sinh_neg]
  ring

theorem boost_axis (t s : ℝ) : east (-s) (east t base) = east (t-s) base := by
  apply equal_xy <;> simp [east,base,sinh_sub]
  ring

theorem zero_axis : east 0 base = base := by apply equal_xy <;> simp [east,base]

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem centerFrame_first (j : Fin 3) (p : UnitVector) :
    (centerFrame a b c j 0 p).x = support a b c (2 * (j.val : Fin 6) - 1) p := by
  rw [← cuff_frame_x ha hb hc]
  change (east (-0) (cuffFrame a b c j p)).x = _
  simp [east]

theorem centerFrame_rim (j : Fin 3) (s t : ℝ) (ht : t ∈ Icc 0 (![a,b,c] j)) :
    centerFrame a b c j s (develop (tile a b c) (rim j (![a,b,c] j) t)) =
      east (t-s) base := by
  change east (-s) (cuffFrame a b c j _) = _
  rw [cuff_frame_rim ha hb hc j t ht,boost_axis]

theorem centerFrame_anchor (j : Fin 3) (s : ℝ) (hs : s ∈ Icc 0 (![a,b,c] j)) :
    centerFrame a b c j s (develop (tile a b c) (rim j (![a,b,c] j) s)) = base := by
  rw [centerFrame_rim ha hb hc j s s hs, sub_self,zero_axis]

theorem cuff_anchor_start (j : Fin 3) (s : ℝ) (hs : s ∈ Icc 0 (![a,b,c] j)) :
    LiesOn (2 * (j.val : Fin 6) - 1) (rim j (![a,b,c] j) s) ↔ s = 0 := by
  rw [← support_develop_zero ha hb hc, ← cuff_frame_x ha hb hc,
    cuff_frame_rim ha hb hc j s hs]
  simp [east,base]

theorem cuff_anchor_finish (j : Fin 3) (s : ℝ) (hs : s ∈ Icc 0 (![a,b,c] j)) :
    LiesOn (2 * (j.val : Fin 6) + 1) (rim j (![a,b,c] j) s) ↔ s = ![a,b,c] j := by
  rw [← support_develop_zero ha hb hc, ← centerFrame_last,
    centerFrame_rim ha hb hc j _ s hs]
  simp [east,base,sub_eq_zero]

#print axioms centerFrame_rim
end
end Klein.Hexagonal
