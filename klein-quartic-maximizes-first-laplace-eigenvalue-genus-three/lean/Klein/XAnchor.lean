import XRun
import XFlatten
/-! Normalize the strip by the start and direction of its first edge.
The other seventeen placements and the closing deck translation are
a finite collection of equations in the disk isometry group. -/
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
def back (s : Wall) := (right_inverse (straighten s)).choose
def anchor := (chartMotion 0).comp (back (pathWall 0))

theorem anchor_eq (z : ℂ) (h : ‖z‖ < 1) :
    anchor.atZ ((straighten (pathWall 0)).atZ z) = place (pathFace 0) z := by
  let s := pathWall 0
  have u := (straighten s).maps h
  have l : (back s).atZ ((straighten s).atZ z) = z :=
    (straighten s).injective_at ((back s).maps u) h
      ((right_inverse (straighten s)).choose_spec _ u)
  rw [anchor,Motion.comp_apply _ _ u,l,chartMotion_apply _ (by decide) h]

structure Alignment : Prop where
  edges : ∀ n : ℕ, 0 < n → n < 18 → Fit straighten anchor n
  period : ∃ f ∈ gamma, anchor.comp (boost (mark 18)) = f.comp anchor

open Symmetry.Projective
theorem deck_id : ∃ k ∈ gamma, ∀ z, k.atZ z = z := by
  have e : e0.reduce = Mat.id := by
    simp only [reduce,e0,residue_one,residue_zero,red_one]
  obtain ⟨w,a,b,n⟩ := e0.kernel e
  obtain ⟨f,ef⟩ := w.principal.represented split_place (n.trans e0_unit)
  refine ⟨f,⟨w,ef⟩,fun z => ?_⟩
  apply Eq.trans _ (e0_act z)
  rw [← w.principal.eval ef,Hurwitz.act,upper,lowerRow,a,b]
  rfl

theorem initial (m : ∀ s, ∀ y ∈ Atlas.interval,
    (straighten s).atZ (pt s y) = W (travel s y,0)) :
    ∃ k ∈ gamma, ∀ y ∈ Atlas.interval,
      k.atZ (stripMap anchor (station 0 y,0)) = pathLift 0 y := by
  obtain ⟨f,ef,idn⟩ := deck_id
  refine ⟨f,ef,?_⟩
  intro y hy
  have v : station 0 y = travel (pathWall 0) y := by
    rw [station,pos,show backwards 0 = false from rfl,mark_zero]
    simp [Glass.turn]
    rfl
  rw [idn,stripMap,Function.comp_apply,v,← m _ _ hy,anchor_eq _
    ((Atlas.radius _ _ (abs_le.mpr hy)).trans_lt (by norm_num))]
  rfl

#print axioms initial
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
