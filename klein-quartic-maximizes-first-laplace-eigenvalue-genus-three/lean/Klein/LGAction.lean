import LGDeck
import LGProjective

/-! # Developing arbitrary integral windings from a unit transformation -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip Box.Spin
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}
namespace Development

structure Action (d : Deck a) where
  R : d.Γ → Mat
  one : PS (R 1) unit
  product : ∀ g h, PS (R (g*h)) (mul (R g) (R h))
  axis : ∀ g, ∃ F I, mul I F = unit ∧ mul F I = unit ∧
    PS (mul F (R g)) (mul (diagonal (d.length g)) F)

namespace Action
variable (D : Action d) {M : Mat} {g : d.Γ} {w : ℝ}

theorem inverse (h : PS (mul M (D.R g)) (mul (diagonal w) M)) :
    PS (mul M (D.R g⁻¹)) (mul (diagonal (-w)) M) := by
  have b := h.symm.right (D.R g⁻¹)
  rw [assoc,assoc] at b
  have e := (D.product g g⁻¹).symm.trans (by rw [mul_inv_cancel];exact D.one)
  have f := (b.trans (e.left M)).left (diagonal (-w))
  rwa [mright,← assoc,add,neg_add_cancel,zero,mleft] at f

theorem join {a b : d.Γ} {u v : ℝ} (h : PS (mul M (D.R a)) (mul (diagonal u) M))
    (k : PS (mul M (D.R b)) (mul (diagonal v) M)) :
    PS (mul M (D.R (a*b))) (mul (diagonal (u+v)) M) := by
  refine ((D.product _ _).left M).trans ?_
  rw [← assoc]
  refine (h.right _).trans ?_
  rw [assoc,← add,assoc]
  exact k.left _

theorem power (h : PS (mul M (D.R g)) (mul (diagonal w) M)) (k : ℤ) :
    PS (mul M (D.R (g ^ k))) (mul (diagonal (k*w)) M) := by
  induction k using Int.induction_on with
  | hz =>
    simpa only [zpow_zero,Int.cast_zero,zero_mul,zero,mleft,mright] using D.one.left M
  | hp n ih =>
    rw [zpow_add,zpow_one,Int.cast_add,Int.cast_one,add_mul,one_mul]
    exact D.join ih h
  | hn n ih =>
    rw [sub_eq_add_neg,zpow_add,zpow_neg_one,Int.cast_add,show ((-1:ℤ):ℝ) = -1 by norm_num,
      add_mul,neg_mul,one_mul]
    exact D.join ih (D.inverse h)
#print axioms power
end Action
end Development
end
end Klein.Pants.Weave

