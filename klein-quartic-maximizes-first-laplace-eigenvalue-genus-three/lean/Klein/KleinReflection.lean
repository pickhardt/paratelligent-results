import XReturn

/-! # Reflection in the developed mirror preserves the deck relation

The first wall passes through the disk origin. Its straightening fixes
the origin and hence is a rotation. The other endpoint determines the
conjugation law for the phase. In arithmetic coordinates the reflection
is a conjugate of a side generator, which preserves the deck relation. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz DeckFrame Broken

private theorem first_rotation (z : ℂ) :
    (straighten 0).atZ z = (straighten 0).phase * z := by
  have a : pt 0 (-1) = 0 := wall_endpoint 0 false
  have b := straighten_start 0
  rw [a,Motion.zero] at b
  simp [Motion.atZ,b]

private theorem first_phase : (straighten 0).phase * ray 0 = conj (straighten 0).phase := by
  let q := pt 0 1
  have p : 0 < ((straighten 0).atZ q).re := straighten_pos 0
  have n : q ≠ 0 := by
    intro e
    rw [first_rotation,e,mul_zero,Complex.zero_re] at p
    exact lt_irrefl _ p
  have nn : conj q ≠ 0 := by simpa using n
  have a : ((straighten 0).atZ q).im = 0 :=
    straighten_real 0 1 (by norm_num [Atlas.interval])
  have e : (straighten 0).atZ q = conj ((straighten 0).atZ q) := by
    apply Complex.ext <;> simp [a]
  rw [first_rotation,map_mul] at e
  have f : ray 0 * conj q = q := (Glass.transport 0 1 false).1
  apply mul_right_cancel₀ nn
  rw [mul_assoc,f,e]

private theorem first_conj (z : ℂ) :
    (straighten 0).atZ (Glass.change 0 z) = conj ((straighten 0).atZ z) := by
  rw [first_rotation,first_rotation,map_mul,Glass.change,if_neg (by decide : (0:Wall) ≠ 2),
    ← mul_assoc,first_phase]

theorem chamber_reflection (i : Face) (s : Wall) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (h : Related gamma (place i x) (place i y)) :
    Related gamma (place i (Glass.change s x)) (place i (Glass.change s y)) := by
  let p := DeckFrame.frame i
  have a := orbit_conj (place_in i hx) h
  rw [place_at i hx,place_at i hy,starRingEnd_self_apply,starRingEnd_self_apply] at a
  have b := p.inv.normal (p.maps (swap_maps hx)) a
  rw [p.reverse (swap_maps hx),p.reverse (swap_maps hy)] at b
  have c := (DeckFrame.wall s).normal (swap_maps hx) b
  have u := (DeckFrame.wall s).maps (swap_maps hx)
  have v := (DeckFrame.wall s).maps (swap_maps hy)
  rw [← identify_mirror fixed_glass s hx,← identify_mirror fixed_glass s hy,
    place_at _ (mirror_in s hx),place_at _ (mirror_in s hy),mirrorMap,mirrorMap,
    swap_involution u,swap_involution v]
  exact orbit_conj (p.maps u) (p.normal u c)

open private right_inverse from XTransfer

private theorem anchor_chart {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ anchor.atZ z = place (pathFace 0) x ∧
      anchor.atZ (conj z) = place (pathFace 0) (Glass.change 0 x) := by
  obtain ⟨p,e⟩ := right_inverse (straighten 0)
  have w : pathWall 0 = 0 := by decide +kernel
  have a (y : ℂ) (h : ‖y‖ < 1) :
      anchor.atZ ((straighten 0).atZ y) = place (pathFace 0) y := by
    simpa only [w] using anchor_eq y h
  refine ⟨p.atZ z,p.maps hz,?_,?_⟩
  · rw [← a _ (p.maps hz),e z hz]
  · rw [← a _ (change_inside _ (p.maps hz)),first_conj,e z hz]

theorem mirror_normal {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (h : Related gamma (anchor.atZ z) (anchor.atZ w)) :
    Related gamma (anchor.atZ (conj z)) (anchor.atZ (conj w)) := by
  obtain ⟨x,hx,a,b⟩ := anchor_chart hz
  obtain ⟨y,hy,c,d⟩ := anchor_chart hw
  rw [a,c] at h
  rw [b,d]
  exact chamber_reflection _ _ hx hy h

#print axioms chamber_reflection
#print axioms mirror_normal

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

