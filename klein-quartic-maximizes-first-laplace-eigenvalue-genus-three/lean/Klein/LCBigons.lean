import LCArcs

/-! # Primitive displacement controls both geodesic bigons -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

theorem independent {u v x y : V} (h : det u v ≠ 0)
    (a : x = u ∨ x = -u) (b : y = v ∨ y = -v) : det x y ≠ 0 := by
  have t {s r : V} (e : det s r ≠ 0) : det s (-r) ≠ 0 := by
    rw [show det s (-r) = -det s r by simp [det];ring]
    exact neg_ne_zero.mpr e
  have j : det x v ≠ 0 := by
    rcases a with rfl|rfl
    · exact h
    · rw [show det (-u) v = -det u v by simp [det];ring]
      exact neg_ne_zero.mpr h
  rcases b with rfl|rfl
  · exact j
  · exact t j

namespace Family
variable (a : Family l)
theorem bigon {i j : ℕ} {p q : V} (h : p ∈ a.hits i j) (k : q ∈ a.hits i j)
    (x : p.1 ≠ q.1) (y : p.2 ≠ q.2) : Nonempty (Bigon l (l i) (l j)) := by
  obtain ⟨u,hu⟩ := (a.sides h.2.1 k.2.1 x).min
  let v := a.sides h.2.2.1 k.2.2.1 y
  have d := a.transverse _ _ h.1 _ _ h.2.2.2
  have neg : -v.u = a.tangent j p.2 ∨ -v.u = -a.tangent j p.2 := v.swap.sign
  have row : a.proj (a.path j p.2) (ray u.x u.u) = a.path j q.2 := by
    rw [← h.2.2.2,u.head,k.2.2.2]
  refine ⟨⟨u.x,u.y,v.x,v.y,⟨u.pos.1,hu,u.sum,v.pos.1,v.pos.2,v.sum⟩,
    u.u,v.u,?_,?_⟩⟩
  · exact a.toCover.motion (valid u.valid u.x) (valid v.valid v.x)
      (row.trans v.head.symm) (distinct u.pos.1 (independent d u.sign v.sign))
  · exact a.toCover.motion (valid u.valid u.x) (valid (unit_neg v.valid) v.y)
      (row.trans v.tail.symm) (distinct u.pos.1 (independent d u.sign neg))
end Family

namespace Cycles
variable (a : Cycles l)

theorem bigons (i j : ℕ) (hi : a.surface.simple i) (hj : a.surface.simple j)
    (h : 2 ≤ a.surface.meet i j) : Nonempty (Bigon l (l i) (l j)) := by
  rw [a.card] at h
  obtain ⟨p,hp,q,hq,n⟩ := one_lt_card.mp h
  have u := a.toFamily.mem.mp hp
  have v := a.toFamily.mem.mp hq
  refine a.toFamily.bigon u v ?_ ?_
  · intro e
    apply n
    refine Prod.ext e (hj u.2.2.1 v.2.2.1 ?_)
    change a.path j p.2 = a.path j q.2
    rw [← u.2.2.2,e,v.2.2.2]
  · intro e
    apply n
    refine Prod.ext (hi u.2.1 v.2.1 ?_) e
    change a.path i p.1 = a.path i q.1
    rw [u.2.2.2,e,v.2.2.2]

#print axioms bigons
end Cycles

end Lifted
end
end Klein.Primitive
