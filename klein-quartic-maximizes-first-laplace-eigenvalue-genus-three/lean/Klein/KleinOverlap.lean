import KleinSeparation
import KleinDistance
import KleinReflection
import KleinUniqueness

/-! # The width 0.98 collar and the stabilizer of its axis
If two points of the developed band agree modulo a deck motion,
the motion commutes with reflection on the entire disk. This
separates different translates of the axis. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open private right_inverse from XTransfer

theorem reflected_normal {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (h : Related gamma z w) : Related gamma (reflected z) (reflected w) := by
  apply mirror_normal (retreat.maps hz) (retreat.maps hw)
  have back (t : ℂ) (j : ‖t‖ < 1) : anchor.atZ (retreat.atZ t) = t :=
    (right_inverse anchor).choose_spec t j
  rwa [back z hz,back w hw]

theorem in_band (s r : ℝ) : ‖pointR s r‖ < 1 := tube.inside _

theorem oppositeR (s r : ℝ) : reflected (pointR s r) = pointR s (-r) :=
  (reflect_axis (W_inside _)).trans (pointR_neg s r).symm

theorem one_contact {k : Motion} (hk : k ∈ gamma) {s r t u : ℝ}
    (hr : |r| ≤ 0.98) (hu : |u| ≤ 0.98)
    (h : k.atZ (pointR s r) = pointR t u) :
    k.atZ (pointR s (-r)) = pointR t (-u) := by
  have p := in_band s (-r)
  have q := in_band s r
  have l := in_band t u
  have a := pointR_dist s r hr
  have m : ‖k.atZ (pointR s (-r)) - k.atZ (pointR s r)‖^2 ≤
      (1.146:ℝ)^2 * ((1-‖k.atZ (pointR s (-r))‖^2)*(1-‖k.atZ (pointR s r)‖^2)) := by
    rw [k.chordScale p q,k.boundaryScale p,k.boundaryScale q]
    refine (mul_le_mul_of_nonneg_left a (mul_pos (k.scaleAt_pos p) (k.scaleAt_pos q)).le).trans_eq ?_
    ring
  rw [h] at m
  have v := reflected_normal q l ⟨k,hk,h⟩
  rw [oppositeR,oppositeR] at v
  exact reflected_unique _ _ _ (k.maps p) l (in_band t (-u)) m (pointR_dist t u hu)
    (orbit_trans (k.maps p) (orbit_symm p ⟨k,hk,rfl⟩) v)

theorem commute_on_disk {k : Motion} (hk : k ∈ gamma) {s r t u : ℝ}
    (hr : |r| ≤ 0.98) (hu : |u| ≤ 0.98)
    (h : k.atZ (pointR s r) = pointR t u) {z : ℂ} (hz : ‖z‖ < 1) :
    k.atZ (reflected z) = reflected (k.atZ z) := by
  refine agree_disk (u := k.atZ ∘ reflected) (v := reflected ∘ k.atZ)
    (fun _ j => (k.jac (reflect_in j)).continuousAt.comp (reflect_cont j))
    (fun _ j => (reflect_cont (k.maps j)).comp (k.jac j).continuousAt)
    (fun _ j => k.maps (reflect_in j)) (fun _ j => reflect_in (k.maps j))
    (fun _ j => orbit_trans (k.maps (reflect_in j)) (orbit_symm (reflect_in j) ⟨k,hk,rfl⟩)
      (reflected_normal j (k.maps j) ⟨k,hk,rfl⟩)) (in_band s r) ?_ hz
  simp only [Function.comp_apply,h,oppositeR,one_contact hk hr hu h]

def mirrorAxis : Set ℂ := {z | ‖z‖ < 1 ∧ reflected z = z}
def fullBand : Set ℂ := {z | ∃ s r, |r| ≤ 0.98 ∧ pointR s r = z}

theorem distinct_disjoint (k : Motion) (hk : k ∈ gamma)
    (h : ¬ Set.MapsTo k.atZ mirrorAxis mirrorAxis) :
    Disjoint (k.atZ '' fullBand) fullBand := by
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨s,r,hr,rfl⟩,rfl⟩ ⟨t,u,hu,e⟩
  apply h
  rintro z ⟨hz,hz'⟩
  exact ⟨k.maps hz,(commute_on_disk hk hr hu e.symm hz).symm.trans (congrArg k.atZ hz')⟩

#print axioms one_contact
#print axioms commute_on_disk
#print axioms distinct_disjoint
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
