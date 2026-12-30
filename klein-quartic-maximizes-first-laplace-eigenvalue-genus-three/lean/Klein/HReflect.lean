import MGReflected

/-! A comparison of cyclic words determines all the changes of frame
between their intermediate gates. We compute these changes from suffix
products. This applies in particular to the topological reflection. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {D : Weave.Deck a} {c g q : Mark.L} {B : Connector D c rank}
  {j : ℕ} {k : Lift} {u v : ℕ → D.Γ}

namespace Stitch

/-- At a suffix, follow the first itinerary to its end, change base point
and follow the second itinerary back to the specified gate. -/
def compareAt (B : Connector D c rank) (j : ℕ) (k : Lift)
    (u v : ℕ → D.Γ) (w : D.Γ) (r : Mark.L) :=
  route (fun p => u p * v p) r * w * (route (B.segmentAt j k) r)⁻¹

theorem advance (w : D.Γ) (p : ℕ) (r : Mark.L) :
    u p * v p * compareAt B j k u v w r =
      compareAt B j k u v w (p::r) * B.segmentAt j k p := by
  simp only [compareAt,rCons,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

def ofReturn (nd : (slots c j).Nodup) (w : D.Γ)
    (h : route (fun p => u p * v p) (slots c j) * w =
      w * route (B.segmentAt j k) (slots c j)) :
    Stitch B j k u v where
  left := compareAt B j k u v w
  middle p := v p * compareAt B j k u v w (back (slots c j) p).tail * (B.seam j p)⁻¹
  cyclic := by
    rw [compareAt,h,mul_inv_cancel_right]
    simp [compareAt,route]
  annulus b p r e := by
    dsimp only
    rw [suffix _ nd b p r e,List.tail_cons,← mul_assoc,← mul_assoc,advance]
    simp only [Connector.segmentAt,Connector.segment,mul_assoc,mul_inv_cancel,mul_one]
  pant b p r e := by
    dsimp only
    rw [suffix _ nd b p r e,List.tail_cons,inv_mul_cancel_right]

end Stitch

/-- The free homotopy data of a reflection. In particular there is no
choice of paths from the base point to the intermediate vertices. -/
structure MirrorWords (B : Connector D c rank) where
  reflect : D.Γ →* D.Γ
  H : Coordinates →+ Coordinates
  induced : ∀ v, H (D.ab v) = D.ab (reflect v)
  anti : ∀ v w, form (H v) (H w) = -form v w
  cuff : ∀ p ∈ c, ∃ u : D.Γ, reflect (D.axis (rank p)) =
    u * (D.axis (rank p))⁻¹ * u⁻¹
  image : ∀ j < 7, ∃ w : D.Γ, reflect (B.start j) * w =
    w * route (B.segmentAt j (fun _ => -Strip.base j)) (slots c j)

def MirrorWords.flip (r : MirrorWords B) (n : Primitive.Named g c q) : Flip B where
  reflect := r.reflect
  H := r.H
  induced := r.induced
  anti := r.anti
  cuff := r.cuff
  turn j hj := by
    have h := Classical.choose_spec (r.image j hj)
    apply Stitch.ofReturn (((Strip.check n).1 ⟨j,hj⟩).1) (Classical.choose (r.image j hj))
    simpa only [Connector.start,route,map_list_prod,List.map_map,Function.comp_def,
      Connector.segment,map_mul] using h

#print axioms Stitch.ofReturn
#print axioms MirrorWords.flip
end
end Klein.Pants.Weave.Paving
