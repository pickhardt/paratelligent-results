import ADrawFlight
import AFrames

/-! In a fixed covering plane the free homotopy class of the routed word
suffices for the entire lifted traversal. The times used here are those
of the actual curves at the two sides of the collars. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L}
  {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {t j : ℕ}

namespace Frames
variable (J : Frames a)

/-- Pull back a point of the chosen lift by the deck change at its gate. -/
def tile (i : ℕ) (s : ℝ) (w : D.Γ) := (J.T w⁻¹).L (a.coding.lifted i s)

theorem tileOver (i : ℕ) (s : ℝ) (w : D.Γ) :
    a.coding.Over (C.path i s) (J.tile i s w) := by
  refine ⟨((J.T w⁻¹).time _).mpr (a.coding.plane i s),?_⟩
  exact (J.over w⁻¹ _ (a.coding.plane i s)).trans (a.coding.over i s)

theorem tileUp (i : ℕ) (s : ℝ) (w : D.Γ) :
    (J.T w).L (J.tile i s w) = a.coding.lifted i s := by
  rw [tile,←J.mul,mul_inv_cancel,J.one]

theorem connect (i : ℕ) (s t : ℝ) {w v step : D.Γ} (h : w * step = v) :
    a.coding.Link i s t (J.tile i s w) (J.tile i t v) step := by
  refine ⟨J.tileOver _ _ _,J.tileOver _ _ _,w,?_,?_⟩
  · exact (J.act w _).symm.trans (J.tileUp i s w)
  · change C.act a.origin (a.identify w) (C.act a.origin (a.identify step) _) = _
    rw [←a.compose,h,←J.act,J.tileUp]

theorem translateSigned (i : ℕ) (s : ℝ) (e : ℤ) (he : Mark.Sign e) :
    a.coding.lifted i (s+e*l i) = (J.T (D.axis i ^ e)).L (a.coding.lifted i s) := by
  have h := a.coding.atPoint i (s+e*l i)
  have p : C.path i (s+e*l i) = C.path i s := by
    rw [←zsmul_eq_mul]
    exact (C.primitive i).zsmul e s
  rw [p,a.coding.signed i s e he,a.coding.compose,a.coding.atPoint] at h
  rw [J.act]
  exact h.symm

theorem tileReturn (i : ℕ) (s : ℝ) (e : ℤ) (he : Mark.Sign e)
    (w v : D.Γ) (h : D.axis i ^ e * w = v) :
    J.tile i s w = J.tile i (s+e*l i) v := by
  subst v
  rw [tile,tile,J.translateSigned _ _ _ he,←J.mul,mul_inv_rev,
    mul_assoc,inv_mul_cancel,mul_one]

end Frames

/-- Only an equality of free homotopy classes is needed, with orientation
recorded by the sign of the primitive period. -/
structure Reading (B : Connector D c rank) (T : Tracks C.surface c q rank)
    (j t : ℕ) where
  dir : ℤ
  sign : Mark.Sign dir
  change : D.Γ
  word : D.axis (rank t) ^ dir * change =
    change * route (B.segmentAt j (T.turns t)) (slots c j)

namespace Reading
variable (r : Reading B T j t) (J : Frames a)

def gauge (w : Mark.L) : D.Γ :=
  r.change * (route (B.segmentAt j (T.turns t)) w)⁻¹

def mid (p : ℕ) : D.Γ := r.gauge (back (slots c j) p) *
  (B.collar j p ^ T.turns t p * B.arc j p)

theorem closure : D.axis (rank t) ^ r.dir * r.gauge (slots c j) = r.gauge [] := by
  rw [gauge,←mul_assoc,r.word,mul_inv_cancel_right]
  simp [gauge,route]

theorem through (nd : (slots c j).Nodup) :
    Steps (slots c j) (fun p w => r.mid p * B.seam j p = r.gauge w) := by
  intro b p w h
  rw [mid,suffix _ nd b p w h,mul_assoc,mul_assoc]
  change r.gauge (p::w) * B.segmentAt j (T.turns t) p = _
  simp only [gauge,rCons,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

def traverse (nd : (slots c j).Nodup) (ne : slots c j ≠ []) :
    Traverse B T a.coding j t where
  dir := r.dir
  sign := r.sign
  first w := J.tile (rank t) (clock T j t (arrival T j t r.dir) w) (r.gauge w)
  next p := J.tile (rank t) (exitTime T j t p) (r.mid p)
  base := by
    have e : clock T j t (arrival T j t r.dir) (slots c j) =
        clock T j t 0 (slots c j) := by
      cases h : slots c j with
      | nil => exact (ne h).elim
      | cons => rfl
    rw [e,clock]
    exact J.tileReturn _ _ _ r.sign _ _ r.closure
  sleeve b p w h := by
    apply J.connect
    rw [mid,suffix _ nd b p w h]
  bridge b p w h := J.connect _ _ _ (r.through nd b p w h)

#print axioms Frames.tileReturn
#print axioms Reading.traverse
end Reading
end
end Klein.Pants.Weave.Paving
