import KleinOverlap

/-! # Comparing two centered coordinates on the mirror
A displacement by x from the first foot has displacement either
x or -x from the second. No orientation choice is required. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric


theorem deck_fixed {k : Motion} (hk : k ∈ gamma) {x : ℂ} (hx : ‖x‖ < 1)
    (e : k.atZ x = x) {z : ℂ} (hz : ‖z‖ < 1) : k.atZ z = z :=
  (agree_disk (u := id) (v := k.atZ) (fun _ _ => continuousAt_id)
    (fun _ b => (k.jac b).continuousAt) (fun _ h => h) (fun _ h => k.maps h)
    (fun _ _ => ⟨k,hk,rfl⟩) hx e.symm hz).symm

private def originAt (s : ℝ) := anchor.comp (boost s)

private theorem originAt_eq (s x : ℝ) :
    (originAt s).atZ (W (x,0)) = pointR (s+x) 0 := by
  rw [originAt,Motion.comp_apply _ _ (W_inside _),shift_axis,pointR,Real.sinh_zero,Real.arctan_zero]
  rfl

private theorem originAt_bar (s : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    reflected ((originAt s).atZ z) = (originAt s).atZ (conj z) := by
  have h : ‖conj z‖ < 1 := by rwa [Complex.norm_conj]
  rw [originAt,Motion.comp_apply _ _ hz,reflect_axis ((boost s).maps hz),
    Motion.comp_apply _ _ h]
  apply congrArg anchor.atZ
  simp only [Motion.atZ,boost,map_div₀,map_add,map_mul,map_one,Complex.conj_ofReal]

private theorem axis_alternative (p : Motion) (a : p.origin = 0) (x : ℝ)
    (e : conj (p.atZ (W (x,0))) = p.atZ (W (x,0))) :
    p.atZ (W (x,0)) = W (x,0) ∨ p.atZ (W (x,0)) = W (-x,0) := by
  have j : ‖p.atZ (W (x,0))‖ = ‖W (x,0)‖ := by simp [Motion.atZ,a,p.unit]
  let z := p.atZ (W (x,0))
  have t : conj z = z := e
  have r : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp
    · have b := congrArg Complex.im t
      rw [Complex.conj_im] at b
      simp only [Complex.ofReal_im]
      linarith
  rw [flip_axis]
  change ‖z‖ = _ at j
  change z = _ ∨ z = _
  rw [r,W_axis,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at j
  rw [r,W_axis,←Complex.ofReal_neg]
  exact (abs_eq_abs.mp j).imp (congrArg Complex.ofReal) (congrArg Complex.ofReal)

open private right_inverse from XTransfer

theorem shift_alternative {k : Motion} (hk : k ∈ gamma) {s t : ℝ}
    (h : k.atZ (pointR s 0) = pointR t 0) (x : ℝ) :
    k.atZ (pointR (s+x) 0) = pointR (t+x) 0 ∨
    k.atZ (pointR (s+x) 0) = pointR (t+ -x) 0 := by
  obtain ⟨b,hb⟩ := right_inverse (originAt t)
  let p := b.comp (k.comp (originAt s))
  have tr (v : ℝ) : (originAt t).atZ (p.atZ (W (v,0))) = k.atZ (pointR (s+v) 0) := by
    rw [show p = b.comp (k.comp (originAt s)) from rfl,Motion.comp_apply b _ (W_inside _),
      hb _ ((k.comp (originAt s)).maps (W_inside _)),
      Motion.comp_apply _ _ (W_inside _),originAt_eq]
  have zero : p.origin = 0 := by
    have j := tr 0
    rw [add_zero,h,←add_zero t,←originAt_eq t 0,add_zero] at j
    have l := (originAt t).injective_at (p.maps (W_inside _)) (W_inside _) j
    rw [W_axis 0] at l
    simpa [Motion.zero] using l
  have f := commute_on_disk hk (by norm_num : |(0:ℝ)| ≤ 0.98)
    (by norm_num) h (in_band (s+x) 0)
  rw [oppositeR,neg_zero,←tr x,originAt_bar _ (p.maps (W_inside _))] at f
  have c : ‖conj (p.atZ (W (x,0)))‖ < 1 := by
    rw [Complex.norm_conj]
    exact p.maps (W_inside _)
  have d := (originAt t).injective_at c (p.maps (W_inside _)) f.symm
  rw [←tr x,←originAt_eq t x,←originAt_eq t (-x)]
  exact (axis_alternative _ zero x d).imp (congrArg _) (congrArg _)

#print axioms shift_alternative
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
