import YFrame
import YStrip

/-! # Centered disk coordinates along the strip
The chosen frame determines the orientation and the initial tangent.
An inverse motion gives the transition map on an open neighbourhood,
including at points lying on chamber edges. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric ComplexColumn
variable {u : UpperUniformization} {g : ℝ}

def centerChart (s : ScalarInputs u g) (x : Faces) : ℂ → ℂ :=
  ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ ∘ direct (item x.1).sign

theorem centerChart_0 (s : ScalarInputs u g) (x : Faces) :
    centerChart s x 0 = place x.1 x.2.val := by
  rw [centerChart,Function.comp_apply,map_zero,Motion.zero,frame_at]

private theorem motion_regular (f : Motion) (e : Bool) :
    ContDiffAt ℝ 2 (f.atZ ∘ direct e) 0 := by
  let L := (direct e).toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContDiffAt ℂ 2 f.atZ (L 0) := by
    unfold Motion.atZ
    refine ContDiffAt.div ?_ ?_ (f.den_ne (by simp : ‖L 0‖ < 1))
    · exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id))
  exact (h.restrict_scalars ℝ).comp 0 L.contDiff.contDiffAt

theorem centerChart_smooth (s : ScalarInputs u g) (x : Faces) :
    ContDiffAt ℝ 2 (centerChart s x) 0 :=
  motion_regular _ _

open private tangent from XMotion
open private right_inverse regular oriented scaled twice from XTransfer

private theorem motion_deriv (f k : Motion) (e : Bool) (p : StripPoint) (ρ : ℝ) (v : ℂ)
    (φ : StripPoint → ℂ) (d : ContDiffAt ℝ 2 φ p) (h : φ p = 0)
    (l : ∀ t, k.atZ (tube.F t) = f.atZ (direct e (φ t)))
    (m : _root_.deriv k.atZ (tube.F p) * fderiv ℝ tube.F p sx =
      _root_.deriv f.atZ 0 * (ρ : ℂ) * direct e v) :
    fderiv ℝ φ p sx = ρ • v := by
  let L := (direct e).toContinuousLinearEquiv.toContinuousLinearMap
  have z : ‖L (φ p)‖ < 1 := by simp [h]
  have u : k.atZ ∘ tube.F = f.atZ ∘ (L ∘ φ) := funext l
  have w := DFunLike.congr_fun (congrArg (fun T => fderiv ℝ T p) u) sx
  dsimp only at w
  have dφ := d.differentiableAt (by norm_num)
  rw [fderiv_comp p ((k.jac (tube.inside p)).differentiableAt.restrictScalars ℝ)
        (tube.smooth.differentiable (by norm_num) p),
    fderiv_comp p ((f.jac z).differentiableAt.restrictScalars ℝ)
      (L.differentiableAt.comp p dφ),
    fderiv_comp p L.differentiableAt dφ,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,L.hasFDerivAt.fderiv,
    tangent _ (tube.inside p),Function.comp_apply,tangent f z,h,map_zero,
    mul_comm,m] at w
  obtain ⟨b,hb,db⟩ := f.derivative (by simp : ‖(0:ℂ)‖ < 1)
  apply (direct e).injective
  apply mul_right_cancel₀ (show _root_.deriv f.atZ 0 ≠ 0 by rwa [db.deriv])
  rw [map_smul,Complex.real_smul]
  exact w.symm.trans (by ring)

private theorem motion_coords (f k : Motion) (e : Bool) (p : StripPoint)
    (a : Axial) (hp : p ∈ rect) (hk : k ∈ gamma)
    (hs : a.sign = (if e then (1:ℝ) else -1)) (h : k.atZ (tube.F p) = f.origin)
    (m : _root_.deriv k.atZ (tube.F p) * fderiv ℝ tube.F p sx =
        _root_.deriv f.atZ 0 * ((Real.cos p.2)⁻¹ / 2 : ℝ) *
          direct e ((a.c:ℂ) + a.s * Complex.I)) :
    ∃ φ : StripPoint → ℂ, ContDiffAt ℝ 2 φ p ∧ φ p = 0 ∧
      (∀ᶠ t in 𝓝 p, Related gamma (tube.F t) ((f.atZ ∘ direct e) (φ t))) ∧
      fderiv ℝ φ p sx = ((Real.cos p.2)⁻¹ / 2 : ℝ) • ((a.c:ℂ) + a.s * Complex.I) ∧
      (∀ᶠ t in 𝓝 p, fderiv ℝ φ t sy = (a.sign * Complex.I : ℂ) * fderiv ℝ φ t sx) ∧
      (∀ᶠ t in 𝓝 p, ‖fderiv ℝ φ t sx‖ = (Real.cos t.2)⁻¹ * factor (φ t)) := by
  obtain ⟨r,hr⟩ := right_inverse f
  let q := r.comp k
  let T : ℂ → ℂ := fun z => direct e (q.atZ z)
  let φ := T ∘ tube.F
  have l (t : StripPoint) : k.atZ (tube.F t) = f.atZ (direct e (φ t)) := by
    change _ = f.atZ (direct e (direct e ((r.comp k).atZ (tube.F t))))
    rw [twice,r.comp_apply k (tube.inside t),hr _ (k.maps (tube.inside t))]
  have z : φ p = 0 := by
    have b : q.atZ (tube.F p) = 0 := by
      apply f.injective_at (q.maps (tube.inside p)) (by simp)
      rw [f.zero,← h,l]
      change _ = f.atZ (direct e (direct e (q.atZ (tube.F p))))
      rw [twice]
    change direct e (q.atZ (tube.F p)) = 0
    rw [b,map_zero]
  have d (t : StripPoint) : ContDiffAt ℝ 2 T (tube.F t) := regular e q _ (tube.inside t)
  have j : ContDiffAt ℝ 2 φ p := (d p).comp p tube.smooth.contDiffAt
  have diff (t v : StripPoint) : fderiv ℝ φ t v =
      fderiv ℝ T (tube.F t) (fderiv ℝ tube.F t v) := by
    rw [show φ = T ∘ tube.F from rfl, fderiv_comp t ((d t).differentiableAt (by norm_num))
      (tube.smooth.differentiable (by norm_num) t)]
    rfl
  refine ⟨φ,j,z,Filter.Eventually.of_forall fun t => ⟨k,hk,l t⟩,
    motion_deriv f k e p _ _ φ j z l m,?_,?_⟩
  · filter_upwards [tube.cr p hp] with t ht
    rw [diff,diff,ht,hs]
    exact (oriented e q _ (tube.inside t) _).trans (by rw [Complex.real_smul,mul_assoc])
  · filter_upwards [continuous_snd.abs.continuousAt.eventually
      (gt_mem_nhds (Strip.core hp))] with t ht
    have n : ‖fderiv ℝ tube.F t sx‖ = (Real.cos t.2)⁻¹ * factor (tube.F t) := by
      rw [cover_sx t ht,cover_scale t ht]
    apply mul_right_cancel₀ (Radial.factor_pos (tube.inside t)).ne'
    rw [diff]
    exact (scaled e q _ (tube.inside t) _).trans (by
      rw [n]
      change factor (φ t) * _ = _
      ring)

theorem centered (s : ScalarInputs u g) :
    ∀ᵐ p ∂rectangle (collar g),
      let a := (halfBand u g).fixed.axes p
      ∃ φ : StripPoint → ℂ, ContDiffAt ℝ 2 φ p ∧ φ p = 0 ∧
        (∀ᶠ t in 𝓝 p, Related gamma (tube.F t) (centerChart s (shearChart u p) (φ t))) ∧
        fderiv ℝ φ p sx = ((Real.cos p.2)⁻¹ / 2 : ℝ) • ((a.c:ℂ) + a.s * Complex.I) ∧
        (∀ᶠ t in 𝓝 p, fderiv ℝ φ t sy = (a.sign * Complex.I : ℂ) * fderiv ℝ φ t sx) ∧
        (∀ᶠ t in 𝓝 p, ‖fderiv ℝ φ t sx‖ = (Real.cos t.2)⁻¹ * factor (φ t)) := by
  filter_upwards [rectangle_ae g,(halfBand u g).fixed.change] with p hp change
  obtain ⟨φ,d,e,r,dx,dy⟩ := change
  obtain ⟨h,k,hk,l,b⟩ := frame_match s p hp (shearChart u p)
    ((halfBand u g).fixed.axes p) φ d e r dx dy
  exact motion_coords ((s.analysis.realized u).tiling.chambers.layout.frame (shearChart u p))
    k (item (shearChart u p).1).sign p ((halfBand u g).fixed.axes p) hp hk h
    (l.trans (frame_at s _).symm) b

#print axioms centerChart_0
#print axioms centerChart_smooth
#print axioms centered
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
