import MGFrames

/-! # Sign of a peripheral trace from unsigned boundary lengths

The image of a boundary element in PSL₂ does not specify the sign
of an SL₂ lift. The alternative with positive trace is impossible
when the difference of the two half lengths is less than the third. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}


open Development Box.Spin

theorem absTrace {A B : Mat} (h : PS A B) : |trace A| = |trace B| := by
  rcases h with rfl | rfl
  · rfl
  · rw [show trace (-B) = -trace B by simp [trace,neg_add,add_comm],abs_neg]

theorem trace_length (D : Action d) (u : d.Γ) :
    |trace (D.R u)| = 2*cosh (d.length u / 2) := by
  obtain ⟨F,I,m,n,h⟩ := D.axis u
  have e := absTrace (h.left I)
  have cycle (A B : Mat) : trace (mul A B) = trace (mul B A) := by unfold trace mul; ring
  rw [← assoc,m,mleft,←assoc,cycle,←assoc,n,mleft] at e
  rw [e,abs_of_pos (by simp [trace,diagonal];positivity)]
  simp only [trace,diagonal,orientation,if_true,Bool.false_eq_true,if_false,cosh_eq]
  rw [show -1/2*d.length u = -(d.length u/2) by ring,
    show 1/2*d.length u = d.length u/2 by ring]
  ring

structure Collar (D : Action d) (a b k s : ℝ) where
  first : d.Γ
  next : d.Γ
  F : Mat
  I : Mat
  cancel : mul I F = unit
  undo : mul F I = unit
  turn₁ : PS (mul F (D.R first)) (mul (diagonal (2*a)) F)
  turn₂ : PS (mul F (D.R next))
    (mul (mul (mul (boost s) (diagonal (-2*b))) (boost (-s))) F)
  third : d.length (first * next) = 2*k

namespace Collar
variable {D : Action d} {a b k s : ℝ} (V : Collar D a b k s)

include V
theorem unsigned :
    |trace (mul (mul (mul (diagonal (2*a)) (boost s)) (diagonal (-2*b))) (boost (-s)))|
      = 2*cosh k := by
  let B := mul (mul (boost s) (diagonal (-2*b))) (boost (-s))
  have e : PS (mul V.F (D.R (V.first * V.next))) (mul (mul (diagonal (2*a)) B) V.F) := by
    refine ((D.product _ _).left V.F).trans ?_
    rw [← assoc]
    refine (V.turn₁.right _).trans ?_
    rw [assoc,assoc];exact V.turn₂.left _
  have h := absTrace (e.left V.I)
  rw [← assoc,V.cancel,mleft,trace_length,V.third,show 2*k/2=k by ring] at h
  have cycle (A B : Mat) : trace (mul A B) = trace (mul B A) := by unfold trace mul;ring
  rw [←assoc,cycle,←assoc,show mul V.F V.I = unit from ?_,mleft] at h
  · simpa only [B,assoc] using h.symm
  · exact V.undo

theorem signed (ha : 0 < a) (hb : 0 < b) (hk : |a-b| < k) :
    Peripheral a b k s := by
  have e := V.unsigned
  unfold Peripheral
  rw [peripheral_trace] at e ⊢
  have v : cosh (a-b) < cosh k := by
    rw [cosh_lt_cosh,abs_of_pos ((abs_nonneg _).trans_lt hk)]
    exact hk
  rw [cosh_sub] at v
  have w := mul_le_mul_of_nonneg_right (one_le_cosh s)
    (mul_nonneg (sinh_nonneg_iff.mpr ha.le) (sinh_nonneg_iff.mpr hb.le))
  rcases abs_choice (2 * (cosh a * cosh b - cosh s * (sinh a * sinh b))) with r|r
  · linarith only [e,v,w,r]
  · linarith only [e,r]

#print axioms signed
end Collar
end Paving
end
end Klein.Pants.Weave
