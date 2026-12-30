import PLaCauchy

/-! # The local contour integral in the bilinear identity

Split the meromorphic differential into its analytic part and a finite
sum of poles. Cauchy's theorem annihilates the first part. Each term
of the second part selects a Taylor coefficient of the primitive.
-/
namespace Bolza.Geo.InfinityChart.Series
open PC PC.Bilinear Filter Topology Complex Metric
open private Bolza.Geo.InfinityChart.Series.poles Bolza.Geo.InfinityChart.Series.polar
  Bolza.Geo.InfinityChart.Series.regular_part from PLaurent
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

variable {P : ℂ → ℂ × ℂ} {f g : Diff} (a : Series P f) (b : Series P g)
    {F : ℂ → ℂ}

private def moment (F : ℂ → ℂ) (i : ℤ) (t : ℂ) :=
  b.coeff (-2-i) * (t⁻¹^(i.toNat+1) * (t⁻¹ * F t))

private theorem polar_moments (F : ℂ → ℂ) (t : ℂ) :
    F t * Bolza.Geo.InfinityChart.Series.polar b t =
      ∑ i ∈ Finset.Icc (0:ℤ) ((b.order:ℤ)-2), b.moment F i t := by
  let s := Finset.Icc (-(b.order:ℤ)) (-2)
  have e : (∑ k ∈ s, b.coeff k * t^k) = Bolza.Geo.InfinityChart.Series.polar b t := by
    apply Finset.sum_subset
    · intro k hk
      have h := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨h.1,by omega⟩
    intro k hk hn
    simp only [s,Finset.mem_Icc] at hn
    rw [Bolza.Geo.InfinityChart.Series.poles,Finset.mem_Icc] at hk
    rw [show k = -1 by omega,b.residue,zero_mul]
  rw [←e,Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun i _ => -2-i) (fun k _ => -2-k) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [s,Finset.mem_Icc] at hi ⊢
    omega
  · intro k hk
    simp only [s,Finset.mem_Icc] at hk ⊢
    omega
  · intro i _; exact sub_sub_cancel (-2) i
  · intro i _; exact sub_sub_cancel (-2) i
  intro i hi
  rw [Finset.mem_Icc] at hi
  have he : t^(-2-i) = (t⁻¹)^(i.toNat+1) * t⁻¹ := by
    rw [← pow_succ, inv_pow,← zpow_natCast,← zpow_neg]
    congr 1
    omega
  unfold moment
  rw [he]
  ring

private theorem nonzero_on {r : ℝ} (hr : 0 < r) (t : ℂ) (ht : t ∈ sphere (0:ℂ) r) :
    t ≠ 0 := by
  intro e
  rw [e,mem_sphere,dist_self] at ht
  exact hr.ne ht

/-- A positive small circle recovers exactly the finite Laurent sum.
The integration constant is immaterial because the second form has zero residue. -/
theorem circle (hf : AnalyticAt ℂ F 0)
    (df : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasDerivAt F (differential P f t) t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), (∮ t in C((0:ℂ),r), F t * differential P g t) =
      2 * (Real.pi:ℂ) * I * a.finiteResidue b := by
  obtain ⟨G,hg,e⟩ := Bolza.Geo.InfinityChart.Series.regular_part b
  have ae := hf.eventually_analyticAt.and (hg.eventually_analyticAt.and
    (eventually_nhdsWithin_iff.mp e))
  obtain ⟨R,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp ae
  filter_upwards [Ioo_mem_nhdsGT hr] with r hr'
  have pos : 0 < r := hr'.1
  have sub : closedBall (0:ℂ) r ⊆ closedBall 0 R := closedBall_subset_closedBall hr'.2.le
  have hd : DifferentiableOn ℂ F (closedBall 0 r) := by
    intro z hz
    exact (h (sub hz)).1.differentiableAt.differentiableWithinAt
  have hc : ContinuousOn (fun t => F t * G t) (closedBall 0 r) := by
    intro z hz
    have H := h (sub hz)
    exact (H.1.continuousAt.mul H.2.1.continuousAt).continuousWithinAt
  have zero : (∮ t in C((0:ℂ),r), F t * G t) = 0 := by
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable pos.le Set.countable_empty hc ?_
    intro z hz
    have H := h (sub (ball_subset_closedBall hz.1))
    exact H.1.differentiableAt.mul H.2.1.differentiableAt
  let S := Finset.Icc (0:ℤ) ((b.order:ℤ)-2)
  have mc : ∀ i ∈ S, ContinuousOn (b.moment F i) (sphere 0 r) := by
    intro i _
    have ci : ContinuousOn (fun t : ℂ => t⁻¹) (sphere 0 r) :=
      continuousOn_id.inv₀ (nonzero_on pos)
    exact continuousOn_const.mul ((ci.pow _).mul
      (ci.mul (hd.continuousOn.mono sphere_subset_closedBall)))
  have sc : ContinuousOn (fun t => ∑ i ∈ S, b.moment F i t) (sphere 0 r) :=
    continuousOn_finset_sum S mc
  calc
    _ = ∮ t in C((0:ℂ),r), F t * G t + ∑ i ∈ S, b.moment F i t := by
      apply circleIntegral.integral_congr pos.le
      intro t ht
      have et := (h (sub (sphere_subset_closedBall ht))).2.2 (nonzero_on pos t ht)
      simp only [S]
      rw [et,← b.polar_moments]
      ring
    _ = ∑ i ∈ S, ∮ t in C((0:ℂ),r), b.moment F i t := by
      rw [circleIntegral.integral_add ((hc.mono sphere_subset_closedBall).circleIntegrable pos.le)
        (sc.circleIntegrable pos.le),zero,zero_add,sum_on_circle S _ pos mc]
    _ = _ := by
      rw [a.finiteResidue_eq_jet b hf df,Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold moment
      rw [circleIntegral.integral_const_mul,cauchy_moment pos hf hd]
      ring

#print axioms circle
end
end Bolza.Geo.InfinityChart.Series
