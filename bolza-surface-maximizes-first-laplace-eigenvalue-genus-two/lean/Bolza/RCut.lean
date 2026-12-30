import RCuPull

/-! # Excision supported in a radial annulus at the pole

The corrected form agrees with the original on the chosen bounded
region. It vanishes at the outer end of the affine chart, and its
antiholomorphic component is supported in the parameter annulus.
-/
namespace Bolza.Geo.Pole
open PC.Bilinear PeriodSym.Curve GeoProducts Filter Topology InfinityChart
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

variable {p : ℂ → ℂ × ℂ} {q : ℂ × ℂ → ℂ} {G : ℂ → ℂ} {g : Diff}

private theorem anti_linear {α : TangentForm} {r : Point} (a : ℂ)
    (h : ∀ v, α r v = v * a) : anti α r = 0 := by
  rw [anti,h,h,← mul_assoc,Complex.I_mul_I,one_mul,neg_one_mul,add_neg_cancel,zero_div]

theorem Radial.support (C : Radial p q G g) (r : Point) (hr : P (abscissa r) ≠ 0)
    (n : anti C.α r ≠ 0) : ∃ t : ℂ, ‖t‖ ∈ Set.Icc C.d.rIn C.d.rOut ∧
      affineX p t = abscissa r ∧ affineY p t = ordinate r := by
  have big : C.A < ‖abscissa r‖ := by
    rcases lt_or_ge ‖abscissa r‖ C.D.rIn with h|h
    · exact (n (anti_linear _ (C.inner_eq r hr h))).elim
    exact C.start.trans_le h
  obtain ⟨tne,x,y⟩ := C.recover r big
  have out : ‖radialParam q r‖ ≤ C.d.rOut := le_of_not_gt fun e =>
    n (anti_linear _ (C.untouched r hr big e))
  refine ⟨_,⟨le_of_not_gt ?_,out⟩,x,y⟩
  intro e
  have b := (C.far _ tne out).1
  rw [x] at b
  exact n (anti_linear 0 (fun v => (C.zero r hr b e v).trans (mul_zero v).symm))

theorem Radial.locally (C : Radial p q G g) (hg : Regular g) :
    LocallyExact (fun _ => 1) C.α := by
  intro z
  simp only [Real.sqrt_one,Complex.ofReal_one,one_mul]
  by_cases e : z.point z.t = none
  · obtain ⟨B,bt⟩ := C.tends
    refine infty_exact _ (max B C.D.rOut) ?_ z e
    intro r hr h
    exact C.zero r hr (lt_of_le_of_lt (le_max_right _ _) h)
      (bt r (lt_of_le_of_lt (le_max_left _ _) h))
  exact finite_exact g hg C.w C.smooth z e

theorem radial_excision (h : LocalParameter p q) {g : Diff} (hg : Regular g) {G : ℂ → ℂ}
    (prim : ∀ᶠ t in 𝓝[≠] (0:ℂ), AnalyticAt ℂ G t ∧ HasDerivAt G (differential p g t) t)
    (R ε : ℝ) (he : 0 < ε) :
    ∃ (d : ContDiffBump (0:ℝ)) (α : TangentForm), d.rOut < ε ∧
      LocallyExact (fun _ => 1) α ∧
      (∀ r : Point, P (abscissa r) ≠ 0 → ‖abscissa r‖ ≤ R →
        ∀ v, α r v = v * g (abscissa r) (ordinate r)) ∧
      (∀ r : Point, P (abscissa r) ≠ 0 → anti α r ≠ 0 →
        ∃ t : ℂ, ‖t‖ ∈ Set.Icc d.rIn d.rOut ∧ affineX p t = abscissa r ∧
          affineY p t = ordinate r) ∧
      (∀ t : ℂ, ‖t‖ ∈ Set.Icc d.rIn d.rOut → ∀ r : Point, abscissa r = affineX p t →
        ordinate r = affineY p t → ∀ v : ℂ, α r (deriv (affineX p) t * v) =
          deriv (affineX p) t * v * g (abscissa r) (ordinate r) -
            fderiv ℝ (fun z : ℂ => d ‖z‖ • G z) t v) := by
  have near : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → q (p z) = z ∧
      affineY p z ^ 2 = P (affineX p z) := by
    filter_upwards [h.left,eventually_nhdsWithin_iff.mp h.ordinary] with z e u
    exact fun n => ⟨e,(u n).1⟩
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp near.eventually_nhds
  obtain ⟨C,i,j⟩ := Radial.choose h prim R (min ε s) (lt_min he hs)
  obtain ⟨jε,js⟩ := lt_min_iff.mp j
  refine ⟨C.d,C.α,jε,C.locally hg,fun r hr hR => C.inner_eq r hr (hR.trans_lt i),C.support,?_⟩
  intro t ht
  refine C.pull t ?_ ht
  have n := norm_pos_iff.mp (C.d.rIn_pos.trans_le ht.1)
  have k := sub (show t ∈ Metric.ball (0:ℂ) s by simpa only [Metric.mem_ball, dist_zero_right] using ht.2.trans_lt js)
  filter_upwards [k,eventually_ne_nhds n] with z a nz using a nz

#print axioms Radial.support
#print axioms Radial.locally
#print axioms radial_excision
end
end Bolza.Geo.Pole
