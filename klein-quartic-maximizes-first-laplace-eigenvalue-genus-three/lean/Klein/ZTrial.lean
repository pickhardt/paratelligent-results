import ZChanged

/-! # A nondegenerate trial for the changed metric

At least one of the first two reference modes is nonconstant. Subtracting
its mean for the changed area gives a trial of strictly positive mass.
Only the reference basis is needed here. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken Filter
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open ComplexTest _root_.Metric
open Symmetry.Canonical ComplexColumn Symmetry.Projective Hurwitz DeckFrame

namespace Changed
variable {u : UpperUniformization} {g : ℝ}
    (s : ScalarInputs u g) {m : Faces → ℂ} {w : KleinCurve → ℝ}

private theorem constant_inner (b : HilbertBasis ℕ ℝ Bulk) (i j : ℕ) {c e : ℝ}
    (hc : ∀ᵐ x ∂μ, b i x = c) (he : ∀ᵐ x ∂μ, b j x = e) :
    (if i = j then (1:ℝ) else 0) = μ.real Set.univ * (c * e) := by
  rw [← orthonormal_iff_ite.mp b.orthonormal,innerL2,← smul_eq_mul,← integral_const]
  refine integral_congr_ae ?_
  filter_upwards [hc,he] with x hx ex
  rw [hx,ex]

theorem varying_mode :
    ∃ i : ℕ, ∀ c : ℝ, ¬ (∀ᵐ x ∂μ, s.spectrum.f i (u.placeMap x) = c) := by
  by_contra h
  have allm (i : ℕ) : ∃ c : ℝ, ∀ᵐ x ∂μ, s.spectrum.cutBasis i x = c := by
    by_contra bad
    apply h
    refine ⟨i, fun c hc => bad ⟨c,?_⟩⟩
    filter_upwards [s.spectrum.on_faces i,hc] with x hx e
    exact hx.trans e
  obtain ⟨c,a⟩ := allm 0
  obtain ⟨e,d⟩ := allm 1
  have h0 := constant_inner _ 0 0 a a
  have h1 := constant_inner _ 1 1 d d
  have h2 := constant_inner _ 0 1 a d
  rw [if_pos rfl] at h0 h1
  rw [if_neg (by decide : (0:ℕ) ≠ 1)] at h2
  have k : (μ.real Set.univ * (c*e))^2 =
      μ.real Set.univ * (c*c) * (μ.real Set.univ * (e*e)) := by ring
  rw [←h0,←h1,←h2] at k
  norm_num at k

variable (hm : Continuous m) (sm : ∀ x, ‖m x‖ < 1) (hw : smooth u w)
include s hm sm hw in
theorem trial :
    ∃ f, smooth u f ∧ (∫ x, f x ∂volumeOn u m w) = 0 ∧
      0 < (∫ x, f x ^ 2 ∂volumeOn u m w) := by
  obtain ⟨i,hi⟩ := varying_mode s
  let F := s.spectrum.f i
  let P := u.placeMap
  let A : Faces → ℝ := fun x => Coframe.area (Real.exp (w (P x))) (m x)
  have dF : smooth u F := s.spectrum.smooth i
  have cF : Continuous F := read_continuous dF
  have cP : Continuous P := cont_place u
  have cA : Continuous A := by
    simp only [A,Coframe.area_eq]
    exact (((read_continuous hw).comp cP).rexp.pow 2).mul (continuous_const.sub (hm.norm.pow 2))
  have pA (x : Faces) : 0 < A x := by
    rw [show A x = _ from Coframe.area_eq _ _]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (by nlinarith only [sm x,norm_nonneg (m x)])
  have iA : Integrable A μ := cA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nz : (∫ x, A x ∂μ) ≠ 0 := by
    intro n
    apply hi 0
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => (pA x).le) iA).mp n] with x hx
    exact ((pA x).ne' hx).elim
  let c := (∫ x, A x * F (P x) ∂μ) / (∫ x, A x ∂μ)
  let f := fun y => F y - c
  have cf : Continuous f := cF.sub continuous_const
  refine ⟨f,dF.sub contDiffOn_const,?_,?_⟩
  · rw [integrate hm sm hw cf]
    change (∫ x, A x * (F (P x) - c) ∂μ) = 0
    have t : Integrable (fun x => A x * F (P x)) μ := (cA.mul (cF.comp cP)).integrable_of_hasCompactSupport (μ:=μ)
      (HasCompactSupport.of_compactSpace _)
    simp only [mul_sub]
    rw [integral_sub t (iA.mul_const c),integral_mul_const,sub_eq_zero,mul_comm _ c]
    exact (div_mul_cancel₀ _ nz).symm
  · rw [integrate hm sm hw (cf.pow 2)]
    let q := fun x => A x * f (P x) ^ 2
    have iq : Integrable q μ :=
      (cA.mul ((cf.comp cP).pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have nn : 0 ≤ q := fun x => mul_nonneg (pA x).le (sq_nonneg _)
    change 0 < ∫ x, q x ∂μ
    refine lt_of_le_of_ne (integral_nonneg nn) ?_
    intro eq
    apply hi c
    filter_upwards [(integral_eq_zero_iff_of_nonneg nn iq).mp eq.symm] with x hx
    change A x * (F (P x) - c)^2 = 0 at hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (pA x).ne'))

include hm sm hw in
theorem eigen_nonneg : 0 ≤ eigen s m w := by
  obtain ⟨f,hf,hz,hp⟩ := trial s hm sm hw
  unfold eigen firstValue
  refine le_csInf ⟨_,f,hf,hz,hp,rfl⟩ ?_
  rintro r ⟨v,_,_,hv,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) hv.le

#print axioms trial
#print axioms eigen_nonneg

end Changed
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
