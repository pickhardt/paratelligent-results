import IChartQuintic
import RealConformal

/-! # Smooth representatives of a marking in the algebraic patches

A centered source disk defines an analytic curve germ. Applying the
marking to this germ gives smooth affine or reciprocal coordinates.
Away from the pole, reciprocal coordinates convert to affine ones by
the ordinary rational change of variables.
-/
namespace Bolza.Crossing.Forward
open Geo Geo.Quintic Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 19000

variable {Q : Geo.Quintic} {p : base.Curve → ℂ → base.Curve}
  {φ : base.Curve ≃ₜ Q.Curve}

theorem curve_germ (a : Forward base p) (x : base.Curve) :
    ∃ g : CurveGerm, g.t = 0 ∧
      ∀ᶠ z in 𝓝 (0:ℂ), basePoint.symm (g.point z) = p x z := by
  rcases a x with ⟨u,v,hu,hv,e,m⟩|⟨u,v,hu,hv,_,e,m⟩
  · refine ⟨⟨false,0,u,v,hu,hv,e⟩,rfl,?_⟩
    filter_upwards [m] with z hz
    simpa only [CurveGerm.point,Bool.false_eq_true,if_false,Equiv.symm_apply_apply] using hz.symm
  · refine ⟨⟨true,0,u,v,hu,hv,e⟩,rfl,?_⟩
    filter_upwards [m] with z hz
    simpa only [CurveGerm.point,if_true,Equiv.symm_apply_apply] using hz.symm

private theorem smooth_three {F : ℂ → ℂ} (a : ContDiffAt ℝ ∞ F 0) :
    ContDiffAt ℝ 3 F 0 :=
  a.of_le (by exact WithTop.coe_le_coe.mpr (show (3:ℕ∞) ≤ ⊤ from le_top))

theorem marked_patch (a : Forward base p) (h : SmoothMap Q φ) (x : base.Curve) :
    (∃ U V : ℂ → ℂ, ContDiffAt ℝ 3 U 0 ∧ ContDiffAt ℝ 3 V 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), V z ^ 2 = Q.f (U z)) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), φ (p x z) = Q.aff (U z,V z)) ∨
    (∃ U V : ℂ → ℂ, ContDiffAt ℝ 3 U 0 ∧ ContDiffAt ℝ 3 V 0 ∧ U 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), V z ^ 2 = Q.rev (U z)) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), φ (p x z) = Q.inf (U z,V z)) := by
  obtain ⟨g,t,w⟩ := curve_germ a x
  obtain ⟨r,u,v,hu,hv,k⟩ := h g
  rw [t] at hu hv k
  have f := smooth_three hu
  have b := smooth_three hv
  cases r with
  | false =>
    simp only [Bool.false_eq_true,if_false] at k
    refine Or.inl ⟨u,v,f,b,k.mono fun _ h => h.1,?_⟩
    filter_upwards [k,w] with z hz h
    rw [← h,hz.2]
  | true =>
    simp only [if_true] at k
    by_cases n : u 0 = 0
    · refine Or.inr ⟨u,v,f,b,n,k.mono fun _ h => h.1,?_⟩
      filter_upwards [k,w] with z hz h
      rw [← h,hz.2]
    · have d := f.continuousAt.eventually_ne n
      refine Or.inl ⟨fun z => (u z)⁻¹,fun z => v z / u z ^ 3,
        f.inv n,(by simp only [div_eq_mul_inv]; exact b.mul ((f.pow 3).inv (pow_ne_zero 3 n))),?_,?_⟩
      · filter_upwards [k,d] with z hz nz
        exact reciprocal nz hz.1
      · filter_upwards [k,w,d] with z hz h nz
        rw [← h,hz.2,Geo.Quintic.inf,if_neg nz]

#print axioms marked_patch
end
end Bolza.Crossing.Forward
