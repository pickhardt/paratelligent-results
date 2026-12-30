import LGBasis
import LGProbe

/-! # Transport to the explicit double

Twist and reflection determine *all* pairings, even for arbitrary
winding. Thus the physical homology can be put in the star basis
without prescribing where any triangular itinerary is sent. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}


namespace Star
open private Klein.Pants.Weave.Double.shift from JGPair

theorem relation (d : Double c) (nd : c.Nodup) (i j : ℕ) (hi : i < 7) (hj : j < 7)
    (r s : Lift) (hr : Legal c i r) (hs : Legal c j s) :
    2 * form (d.loop i r) (d.loop j s) =
      (c.map (fun p => (r p - s p)*flow c i p*flow c j p)).sum := by
  have h := d.anti (d.loop i r) (d.loop j s)
  rw [flip d hi hr,flip d hj hs,d.shift _ _ hi hj _ _ hr hs nd (List.Subset.refl _)] at h
  linarith only [h]

theorem pairing_eq (d e : Double c) (nd : c.Nodup) (u v : Route c) :
    form (vector d u) (vector d v) = form (vector e u) (vector e v) := by
  rcases u with ⟨p,hp⟩|⟨i,r,hr⟩ <;> rcases v with ⟨w,hw⟩|⟨j,s,hs⟩
  · exact (d.disjoint _ hp _ hw).trans (e.disjoint _ hp _ hw).symm
  · refine (skew _ _).trans ((congrArg Neg.neg ?_).trans (skew _ _).symm)
    exact (d.read _ j.isLt _ hs _ hp).trans (e.read _ j.isLt _ hs _ hp).symm
  · exact (d.read _ i.isLt _ hr _ hw).trans (e.read _ i.isLt _ hr _ hw).symm
  · exact mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      ((relation d nd _ _ i.isLt j.isLt r s hr hs).trans
        (relation e nd _ _ i.isLt j.isLt r s hr hs).symm)

def adapt (d : Double c) (n : Primitive.Named g c q) : Related where
  idx := Route c
  u := vector d
  v := vector (Integral.witness n)
  pair := pairing_eq _ _ (Integral.good n).2.2
  probe := probe n
  axes := probes n

theorem on_loop (d : Double c) (n : Primitive.Named g c q) (j : ℕ) (hj : j < 7)
    (r : Lift) (hr : Legal c j r) :
    (adapt d n).change (d.loop j r) = (Integral.witness n).loop j r :=
  (adapt d n).acts (.inr ⟨⟨j,hj⟩,r,hr⟩)

theorem on_cuff (d : Double c) (n : Primitive.Named g c q) (p : ℕ) (hp : p ∈ c) :
    (adapt d n).change (d.cuff p) = (Integral.witness n).cuff p :=
  (adapt d n).acts (.inl ⟨p,hp⟩)

#print axioms adapt
end Star

end
end Klein.Pants.Weave

