import NRFano
/-! The contragredient Fano action exchanges the point and line
classes precisely on the orientation-reversing projective maps. -/
namespace Klein.Stability.Symmetry.Fano
open Finset ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

set_option maxHeartbeats 45000000 in
theorem orient (g : Symmetry.G) : (expect (Projective.cls g)).1 = !(item g).sign := by
  have t : Column.group.all (fun m => decide ((expect (Projective.label m)).1 = !m.sign)) := by
    decide +kernel
  rw [← labelled]
  exact of_decide_eq_true (List.all_eq_true.mp t _ (Projective.named g))

theorem color (g : Symmetry.G) (x : P) : (act (item g) (point x)).1 = !(item g).sign := by
  have q : good (act (item g)) (Projective.label (item g)) :=
    by unfold good;exact of_decide_eq_true (List.all_eq_true.mp census _ (Projective.named _))
  rw [q.2 x,labelled,orient]

theorem twist (g : Symmetry.G) (i j : V) :
    (six false).R g i j =
      if (item g).sign then (six true).R g i j else -(six true).R g i j := by
  change image false (act (item g)) i j = if (item g).sign then image true (act (item g)) i j
    else -image true (act (item g)) i j
  cases h : (item g).sign <;> simp [image,combo,W,color,h,factor,neg_div,sum_neg_distrib]
#print axioms twist
end
end Klein.Stability.Symmetry.Fano
