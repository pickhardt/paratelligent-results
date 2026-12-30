import XChain
import MBRayleigh
import Mathlib.Analysis.Calculus.LHopital

/-! # Quadratic arcs and the centered second difference

The symmetric difference of the first derivatives has slope twice the
second derivative at the center. Applying the one-sided quotient rule
for limits to the original difference gives the desired stencil. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

private theorem scalar_stencil {f : ℝ → ℝ} (h : ContDiffAt ℝ 2 f 0) :
    Tendsto (fun t : ℝ => ((f t - f 0) + (f (-t) - f 0)) / t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (secondAt f 0 1 1)) := by
  let g := fun t => fderiv ℝ f t 1
  let b := secondAt f 0 1 1
  have d : HasDerivAt g b 0 := by
    have e : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := h.fderiv_right (by norm_num)
    have k : DifferentiableAt ℝ g 0 :=
      (e.differentiableAt le_rfl).clm_apply (differentiableAt_const _)
    have r := k.hasFDerivAt.hasDerivAt
    rw [show fderiv ℝ g 0 1 = b from second_axis h 1 1] at r
    exact r
  have negD : HasDerivAt (fun t => g (-t)) (-b) 0 := by
    have a : HasDerivAt g b (-0) := by simpa using d
    simpa [Function.comp_def] using a.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have lim : Tendsto (fun t : ℝ => (g t - g (-t)) / (2*t)) (𝓝[>] 0) (𝓝 b) := by
    have u := (d.sub negD).tendsto_slope_zero_right.div_const 2
    simp only [zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul,
      show (b - -b)/2 = b by ring] at u
    refine u.congr' (Eventually.of_forall fun t => ?_)
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have df : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t := by
    filter_upwards [h.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by norm_num)).hasDerivAt
  have tn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x:=(0:ℝ))).neg.tendsto
  have c := h.continuousAt.tendsto
  refine HasDerivAt.lhopital_zero_nhdsGT (f':=fun t => g t - g (-t))
    (g':=fun t => 2*t) ?_ ?_ ?_ ?_ ?_ lim
  · filter_upwards [df.filter_mono nhdsWithin_le_nhds,
      (tn.eventually df).filter_mono nhdsWithin_le_nhds] with t a k
    simpa [Function.comp_def,sub_eq_add_neg] using
      (a.sub_const (f 0)).add ((k.comp t (hasDerivAt_id' t).neg).sub_const (f 0))
  · exact Eventually.of_forall fun t => by simpa using (hasDerivAt_id' t).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (ne_of_gt ht)
  · simpa using ((c.sub_const (f 0)).add ((c.comp tn).sub_const (f 0))).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  · simpa using ((continuousAt_id (x:=(0:ℝ))).pow 2).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))

def jetArc (v a : ℂ) (t : ℝ) : ℂ := t • v + (t^2 / 2 : ℝ) • a

theorem jetArc_zero (v a : ℂ) : jetArc v a 0 = 0 := by simp [jetArc]

theorem jetArc_smooth (v a : ℂ) : ContDiff ℝ 2 (jetArc v a) := by
  exact (contDiff_id.smul contDiff_const).add
    (((contDiff_id.pow 2).div_const 2).smul contDiff_const)

theorem jetArc_velocity (v a : ℂ) (t : ℝ) :
    fderiv ℝ (jetArc v a) t 1 = v + t • a := by
  have d := hasDerivAt_id' t
  have p : HasDerivAt (fun r : ℝ => r^2/2) t t := by
    convert (d.pow 2).div_const 2 using 1
    ring
  have h := (d.smul (hasDerivAt_const t v)).add (p.smul (hasDerivAt_const t a))
  rw [fderiv_deriv]
  simpa only [smul_zero,zero_add,one_smul] using h.deriv

theorem jetArc_acceleration (v a : ℂ) : secondAt (jetArc v a) 0 1 1 = a := by
  rw [← second_axis (jetArc_smooth v a).contDiffAt]
  simp only [jetArc_velocity]
  rw [fderiv_deriv]
  simpa using ((hasDerivAt_const (0:ℝ) v).add
    ((hasDerivAt_id' (0:ℝ)).smul (hasDerivAt_const 0 a))).deriv

theorem arc_limit {U : ℂ → ℝ} (h : ContDiffAt ℝ 2 U 0) (v a : ℂ) :
    Tendsto (fun t : ℝ => ((U (jetArc v a t) - U 0) + (U (jetArc v a (-t)) - U 0)) / t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ U 0 a + secondAt U 0 v v)) := by
  have b : ContDiffAt ℝ 2 U (jetArc v a 0) := by rw [jetArc_zero]; exact h
  have s : ContDiffAt ℝ 2 (jetArc v a) 0 := (jetArc_smooth v a).contDiffAt
  have k := scalar_stencil (b.comp 0 s)
  rw [second_comp b s,jetArc_acceleration,jetArc_velocity] at k
  simpa only [Function.comp_apply,jetArc_zero,zero_smul,add_zero] using k

#print axioms arc_limit
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
