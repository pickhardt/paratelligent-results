import DBall
import DLabel

/-! Exhaust the free elementary crossings in either direction. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def Cross (p : Marking) (x y : Raw) : Prop :=
  (sheet x = sheet y ∧ view p x = view p y) ∨
  (∃ j t, x.2.2 = seamPoint j t ∧ x.1 = y.1 ∧ x.2.2 = y.2.2) ∨
  ∃ i e b c s t, matchAt (width p i) (shift p i) b c s t ∧
    x = bank (terminal i e) b (width p i) s ∧
    y = bank (terminal i (!e)) c (width p i) t

theorem Cross.symm {p : Marking} {x y : Raw} (h : Cross p x y) : Cross p y x := by
  rcases h with ⟨a,b⟩ | ⟨j,t,eq,e,f⟩ | ⟨i,e,b,c,s,t,a,rfl,rfl⟩
  · exact .inl ⟨a.symm,b.symm⟩
  · exact .inr (.inl ⟨j,t,f.symm.trans eq,e.symm,f.symm⟩)
  · exact .inr (.inr ⟨i,!e,c,b,t,s,match_swap.mp a,rfl,by rw [Bool.not_not]⟩)

theorem cross_of_leg {p : Marking} {x y : Raw}
    (h : (net p).leg x y 0 ∨ (net p).leg y x 0) : Cross p x y := by
  have forward {u v : Raw} {a : ℝ} (l : (net p).leg u v a) (ha : a = 0) :
      Cross p u v := by
    change Leg (width p) (shift p) _ _ _ at l
    cases l with
    | inside => exact .inl ⟨rfl,dist_eq_zero.mp ((chord_dist _ _ _).symm.trans ha)⟩
    | seam v b j t => exact .inr (.inl ⟨j,t,rfl,rfl,rfl⟩)
    | stitch i b c s t h => exact .inr (.inr ⟨i,true,b,c,s,t,h,rfl,rfl⟩)
  exact h.elim (fun a => forward a rfl) (fun a => (forward a rfl).symm)

end
end Klein.Hexagonal
