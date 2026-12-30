import EJoin
import ECuffPath

/-! # Repair an inexact match by an arc of the cuff
A twist error δ can be paid for at unit cost per unit of arclength.
The argument uses the full circle, so the arc may pass a seam foot.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

private theorem switch (p : Marking) (i : Fin 6) (e : Bool)
    (z : AddCircle (2 * width p i)) :
    cuffCircle p i e z = cuffCircle p i (!e) (shift p i - z) := by
  cases e
  · change cuffCircle _ _ false _ = cuffCircle _ _ true _
    rw [cuffCircle_twist,sub_sub_cancel]
  · exact cuffCircle_twist p i z

theorem corrected_bank (p : Marking) (i : Fin 6) (e b c : Bool) (s t δ : ℝ)
    (h : matchAt (width p i) (shift p i - δ) b c s t) :
    cuffCircle p i e (signed b s + δ : ℝ) = cuffBank p i (!e) c t := by
  obtain ⟨_,ht,n,hn⟩ := h
  rw [switch,← cuffCircle_signed p i (!e) c ht,← AddCircle.coe_sub]
  apply congrArg
  rw [eq_comm,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  exact ⟨n,by rw [zsmul_eq_mul];linarith only [hn]⟩

def OnCuffs (p : Marking) (z : Glued p) :=
  ∃ (i : Fin 6) (e : Bool) (x : AddCircle (2 * width p i)), z = cuffCircle p i e x

theorem repair (p : Marking) (A B : Port) (i : Fin 6) (r s : Rod) (k : Code) (δ : ℝ)
    (hw : width p i = 4*scale)
    (hv : ∃ n : ℤ, shift p i = (digit k:ℝ)*scale + n*(8*scale) + δ)
    (f : Follows A B i) (h : fits r s k) :
    ∃ a : Strand (Glued p), a.run 0 = place p A.1 (!r.pos) (leave A.2 r) ∧
      a.run 1 = place p B.1 (!s.pos) (enter B.2 s) ∧
      a.cost ≤ |δ| ∧ ∀ t, OnCuffs p (a.run t) := by
  have ends : ∃ e : Bool, terminal i e = (A.1,A.2+1) ∧ terminal i (!e) = B := by
    rcases f with ⟨x,y⟩ | ⟨x,y⟩
    · exact ⟨true,x.symm,y.symm⟩
    · exact ⟨false,x.symm,y.symm⟩
  obtain ⟨e,he,hd⟩ := ends
  have H : matchAt (width p i) (shift p i - δ) (!r.pos) (!s.pos)
      (len r.stop) (4*scale-len s.start) := by
    rw [hw]
    obtain ⟨m,hm⟩ := hv
    exact fits_match _ _ k _ ⟨m,by rw [hm,add_sub_cancel_right]⟩ h
  let t := signed (!r.pos) (len r.stop)
  obtain ⟨a,ha,hb,hc,hs⟩ := cuff_strand p i e t (t+δ)
  refine ⟨a,?_,?_,?_,?_⟩
  · unfold t at ha
    rw [ha,cuffCircle_signed p i e _ H.1,cuffBank,he,hw]
    rfl
  · unfold t at hb
    rw [hb,corrected_bank p i e _ _ _ _ _ H,cuffBank,hd,hw]
    rfl
  · rwa [add_sub_cancel_left] at hc
  · intro u
    obtain ⟨z,hz⟩ := hs u
    exact ⟨i,e,z,hz⟩

#print axioms repair
end
end Klein.Hexagonal.KleinMap
