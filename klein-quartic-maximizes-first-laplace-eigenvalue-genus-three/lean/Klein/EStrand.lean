import ECurve
import DSplit
import DCompactPath
import DJump

/-! # A strand contained in one tile

A convex developed tile has minimizing segments. Mapping a segment
back to the metric quotient preserves its prescribed cost as a budget
even if shortcuts elsewhere lower the ambient distance.
-/
namespace Klein.Hexagonal.KleinMap
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

theorem tile_segments (p : Marking) (v : Fin 4) :
    Segments (↥(range (develop (corners (width p) v)))) := by
  let V := corners (width p) v
  letI : CompactSpace (↥(range (develop V))) :=
    isCompact_iff_compactSpace.mp (isCompact_range (view_continuous V))
  apply segments_of_split
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ t ht k
  change t ≤ dist (develop V x) (develop V y) at k
  rw [← chord_dist] at k
  obtain ⟨z,hz,h⟩ := tile_split (width_pos p (edgeAt v 0)) (width_pos p (edgeAt v 1))
    (width_pos p (edgeAt v 2)) x y t ht k
  refine ⟨⟨develop V z,z,rfl⟩,?_,?_⟩
  · change dist (develop V x) (develop V z) ≤ t
    rw [← chord_dist]
    exact hz
  · change dist (develop V z) (develop V y) ≤ dist (develop V x) (develop V y) - t
    rw [← chord_dist,← chord_dist]
    exact h

theorem tile_strand (p : Marking) (v : Fin 4) (b : Bool) (x y : Hull) :
    ∃ a : Strand (Glued p), a.run 0 = place p v b x ∧ a.run 1 = place p v b y ∧
      a.cost = chordCost (corners (width p) v) x y ∧ ∀ t, ∃ z, a.run t = place p v b z := by
  let V := corners (width p) v
  let T := ↥(range (develop V))
  let point : Hull → T := fun z => ⟨develop V z,z,rfl⟩
  obtain ⟨γ,c,e₀,e₁,d⟩ := tile_segments p v (point x) (point y)
  have rep (u : T) : ∃ z, develop V z = u.val := u.property
  choose z hz using rep
  let f : T → Glued p := fun u => place p v b (z u)
  have upper (a b' : Hull) :
      dist (place p v b a) (place p v b b') ≤ dist (develop V a) (develop V b') := by
    rw [← chord_dist]
    exact (net p).realized (.inside ..)
  have hf (u w : T) : dist (f u) (f w) ≤ dist u w := by
    have k := upper (z u) (z w)
    rw [hz,hz] at k
    exact k
  have fixed (a : Hull) : f (point a) = place p v b a := by
    have k := upper (z (point a)) a
    rw [hz] at k
    change dist (f (point a)) _ ≤ dist (develop V a) (develop V a) at k
    rw [dist_self] at k
    exact dist_le_zero.mp k
  have cf : Continuous f := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro u w
    simpa only [NNReal.coe_one,one_mul] using hf u w
  let a : unitInterval → Glued p := fun t => f (γ t.val)
  have ca : Continuous a := cf.comp (c.comp continuous_subtype_val)
  have ck (t u : unitInterval) :
      dist (a t) (a u) ≤ chordCost V x y * dist t u := by
    apply (hf (γ t.val) (γ u.val)).trans
    change _ ≤ chordCost V x y * dist t.val u.val
    rw [chord_dist V x y,Real.dist_eq,mul_comm]
    rcases le_total u.val t.val with hu|ht
    · rw [abs_of_nonneg (sub_nonneg.mpr hu)]
      exact d _ _ hu
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht),dist_comm]
      exact d _ _ ht
  refine ⟨⟨a,ca,chordCost V x y,cost_ge _ _ _,ck⟩,?_,?_,rfl,fun t => ⟨z (γ t.val),rfl⟩⟩
  · change f (γ 0) = _
    rw [e₀,fixed]
  · change f (γ 1) = _
    rw [e₁,fixed]

#print axioms tile_segments
#print axioms tile_strand
end
end Klein.Hexagonal.KleinMap
