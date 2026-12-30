import YFrameOrigin

/-! # Orientation and scale of the axial derivative
A local deck motion identifies the two lifts. Differentiating in both
coordinate directions recovers the orientation of the axial frame
and the complex derivative in the longitudinal direction. -/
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

open private tangent from XMotion

private theorem deck_tangents (q : Tube) (p : StripPoint) (x : Faces) (φ : StripPoint → ℂ)
    (d : DifferentiableAt ℝ φ p) (e : φ p = x.2.val)
    (r : ∀ᶠ t in 𝓝 p, Related gamma (q.F t) (place x.1 (φ t))) :
    ∃ k ∈ gamma, k.atZ (q.F p) = place x.1 x.2.val ∧
      ∀ v : StripPoint, _root_.deriv k.atZ (q.F p) * fderiv ℝ q.F p v =
        fderiv ℝ (place x.1) x.2.val (fderiv ℝ φ p v) := by
  have i : ‖φ p‖ < 1 := e.symm ▸ x.2.property.1
  have j := place_diff x.1 i
  obtain ⟨k,hk,h⟩ := local_deck (f:=q.F) (g:=place x.1 ∘ φ) q.smooth.continuous.continuousAt
    (j.continuousAt.comp d.continuousAt) (q.inside p) (place_in _ i) r
  have m : k.atZ ∘ q.F =ᶠ[𝓝 p] place x.1 ∘ φ := h
  refine ⟨k,hk,?_,?_⟩
  · rw [←e]
    exact h.self_of_nhds
  · intro v
    have l := DFunLike.congr_fun (m.fderiv_eq (𝕜:=ℝ)) v
    rw [fderiv_comp p ((k.jac (q.inside p)).differentiableAt.restrictScalars ℝ)
      (q.smooth.differentiable (by norm_num) p),fderiv_comp p j d,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      tangent k (q.inside p),e] at l
    exact (mul_comm _ _).trans l

private theorem orientation_from_turn (b : Bool) (ε : ℝ) (v d z : ℂ)
    (nz : z ≠ 0) (a : z = d * direct b v)
    (c : Complex.I * z = d * direct b (ε • (Complex.I * v))) :
    ε = (if b then (1:ℝ) else -1) := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero nz)
  rw [map_smul,direct_mul,Complex.real_smul] at c
  cases b
  · simp only [direct_value,Bool.false_eq_true,if_false,Complex.conj_I] at c a
    rw [if_neg (by decide : false ≠ true),Complex.ofReal_neg,Complex.ofReal_one]
    linear_combination c + ε * Complex.I * a
  · simp only [direct_value,if_true] at c a
    rw [if_pos rfl,Complex.ofReal_one]
    linear_combination -c + ε * Complex.I * a

theorem frame_match (s : ScalarInputs u g) (p : StripPoint) (hp : p ∈ rect) (x : Faces)
    (a : Axial) (φ : StripPoint → ℂ) (d : DifferentiableAt ℝ φ p) (e : φ p = x.2.val)
    (r : ∀ᶠ t in 𝓝 p, Related gamma (tube.F t) (place x.1 (φ t)))
    (dx : fderiv ℝ φ p sx = ((collar g).density p.2 * factor x.2.val) •
      ((a.c:ℂ) + a.s * Complex.I))
    (dy : fderiv ℝ φ p sy = a.sign • (Complex.I * fderiv ℝ φ p sx)) :
    a.sign = (if (item x.1).sign then (1:ℝ) else -1) ∧
    ∃ k ∈ gamma, k.atZ (tube.F p) = place x.1 x.2.val ∧
      _root_.deriv k.atZ (tube.F p) * fderiv ℝ tube.F p sx =
        _root_.deriv ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ 0 *
          ((collar g).density p.2 / 2 : ℝ) * direct (item x.1).sign ((a.c:ℂ) + a.s * Complex.I) := by
  obtain ⟨k,hk,he,j⟩ := deck_tangents tube p x φ d e r
  let ρ := (collar g).density p.2
  let v := (a.c:ℂ) + a.s * Complex.I
  let D := _root_.deriv ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ 0
  let z := _root_.deriv k.atZ (tube.F p) * fderiv ℝ tube.F p sx
  have n : z ≠ 0 := by
    obtain ⟨w,hw,l⟩ := k.derivative (tube.inside p)
    unfold z
    rw [l.deriv]
    apply mul_ne_zero hw
    apply norm_pos_iff.mp
    rw [tube.metric p hp]
    exact mul_pos (collar_density_pos g hp) (Radial.factor_pos (tube.inside p))
  have t (y : ℂ) : fderiv ℝ (place x.1) x.2.val ((ρ * factor x.2.val) • y) =
      D * ((ρ / 2 : ℝ) : ℂ) * direct (item x.1).sign y := by
    rw [mul_smul,map_smul,frame_tangent s x,Complex.real_smul]
    change (ρ:ℂ) * (D * _ * _) = _
    push_cast
    ring
  have l : z = D * ((ρ / 2 : ℝ) : ℂ) * direct (item x.1).sign v :=
    (j sx).trans ((congrArg _ dx).trans (t v))
  refine ⟨orientation_from_turn _ _ _ _ _ n l ?_,k,hk,he,l⟩
  have m := j sy
  rw [(tube.cr p hp).self_of_nhds,mul_left_comm,dy,dx,mul_smul_comm,
    smul_comm a.sign, t] at m
  exact m

#print axioms frame_match
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
