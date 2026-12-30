import CKReference
import ETable
import CMTurns

/-! # Reading twists from unsigned seam-foot offsets

Each cuff has two seam feet, half a period apart. An unsigned displacement
of one midpoint step between feet therefore leaves precisely four possible
residues, the odd digits modulo eight. The two constant words of residues
1 and 7 describe the reference metric up to reflection and full twists.
-/
namespace Klein.Hexagonal.KleinMap
open Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

def Reads (p : Marking) (k : Fin 6 → Code) : Prop :=
  ∀ i, ∃ n : ℤ, shift p i = (digit (k i) : ℝ)*scale + n*(8*scale)

structure FootData (p : Marking) : Prop where
  hw : ∀ i, width p i = 4*scale
  foot : ∀ i, ∃ s t : ℝ, (s = 0 ∨ s = width p i) ∧ (t = 0 ∨ t = width p i) ∧
    ∃ n : ℤ, |shift p i - s - t - n*(2*width p i)| = scale

theorem FootData.reads {p : Marking} (h : FootData p) : ∃ k, Reads p k := by
  have ex : ∀ i, ∃ k : Code, ∃ n : ℤ, shift p i = (digit k : ℝ)*scale + n*(8*scale) := by
    intro i
    obtain ⟨s,t,hs,ht,n,e⟩ := h.foot i
    rw [h.hw i] at hs ht e
    rcases (abs_eq scale_pos.le).mp e with e | e <;>
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    case' inl.inl.inl => refine ⟨0,n,?_⟩
    case' inl.inl.inr => refine ⟨2,n,?_⟩
    case' inl.inr.inl => refine ⟨2,n,?_⟩
    case' inl.inr.inr => refine ⟨0,n+1,?_⟩
    case' inr.inl.inl => refine ⟨3,n-1,?_⟩
    case' inr.inl.inr => refine ⟨1,n,?_⟩
    case' inr.inr.inl => refine ⟨1,n,?_⟩
    case' inr.inr.inr => refine ⟨3,n,?_⟩
    all_goals
      norm_num [digit, show (3 : Code).val = 3 by rfl]
      linarith only [e]
  choose k hk using ex
  exact ⟨k,hk⟩

private theorem refWidth (i : Fin 6) : width reference i = 4*scale := by
  rw [width,coords,if_pos]
  exact Nat.mod_lt _ (by decide)

private theorem refShift (i : Fin 6) : shift reference i = scale := by
  rw [shift,coords,if_neg]
  simp [twist]

theorem isometric_reference {p : Marking} {k : Fin 6 → Code}
    (hw : ∀ i, width p i = 4*scale) (hr : Reads p k)
    (hk : (∀ i, k i = 0) ∨ (∀ i, k i = 3)) :
    Nonempty (Glued p ≃ᵢ Glued reference) := by
  have w : width p = width reference := funext fun i => (hw i).trans (refWidth i).symm
  rcases hk with hk | hk
  · refine ⟨(retwist w ?_).symm⟩
    intro i
    obtain ⟨n,e⟩ := hr i
    refine ⟨n,?_⟩
    rw [e,hk i,refShift,refWidth]
    rw [show digit 0 = 1 by decide,Int.cast_one]
    ring
  · let q : Marking := ⟨fun i => if i.val < 6 then 4*scale else -scale, by
      intro i hi
      simp only [if_pos hi]
      exact mul_pos (by norm_num) scale_pos⟩
    have qw : width q = width reference := by
      funext i
      rw [refWidth]
      exact if_pos (Nat.mod_lt _ (by decide))
    have qs : shift q = -shift reference := by
      funext i
      rw [Pi.neg_apply,refShift]
      simp [shift,q,twist]
    refine ⟨((reflect qw qs).trans (retwist (w.trans qw.symm) ?_)).symm⟩
    intro i
    obtain ⟨n,e⟩ := hr i
    refine ⟨n+1,?_⟩
    rw [e,hk i,qs,Pi.neg_apply,refShift,qw,refWidth]
    rw [show digit 3 = 7 by decide,Int.cast_ofNat,Int.cast_add,Int.cast_one]
    ring

#print axioms FootData.reads
#print axioms isometric_reference

end
end Klein.Hexagonal.KleinMap
