import KleinTensors

/-! # Longitudinal cancellation of the mixed Hessian
The trace correction has no mixed entry in conformal coordinates.
For the metric sec²(t)(ds²+dt²), the remaining entry is the s-derivative
of u_t - tan(t) u. Its integral vanishes for every transverse weight. -/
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
open Set

theorem cancel_parallel {a b v w : ℝ → ℝ} {d : ℝ}
    (ha : ∀ s ∈ Icc 0 (mark 18), HasDerivAt a (v s) s)
    (hb : ∀ s ∈ Icc 0 (mark 18), HasDerivAt b (w s) s)
    (ea : a (mark 18) = a 0) (eb : b (mark 18) = b 0)
    (hi : IntervalIntegrable (fun s => w s - d * v s) volume 0 (mark 18)) :
    (∫ s in Ioc 0 (mark 18), w s - d * v s) = 0 := by
  rw [←intervalIntegral.integral_of_le mark_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun s => b s - d * a s) _ hi,
    ea,eb,sub_self]
  rw [uIcc_of_le mark_pos.le]
  exact fun s h => (hb s h).sub ((ha s h).const_mul d)

def mixedHessian (U : StripPoint → ℝ) (p : StripPoint) :=
  secondAt U p sx sy - Real.tan p.2 * fderiv ℝ U p sx

def orthogonalMixed (U : StripPoint → ℝ) (p : StripPoint) :=
  Real.cos p.2 ^ 2 * mixedHessian U p

theorem mixed_parallel {U : StripPoint → ℝ}
    (d : ContDiff ℝ 2 U) (k : Seam (collar g) U) {t : ℝ} (ht : t ∈ Icc 0 width) :
    (∫ s in Ioc 0 (mark 18), mixedHessian U (s,t)) = 0 := by
  have p (s : ℝ) : HasDerivAt (fun r : ℝ => (r,t)) sx s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  have l : ContDiff ℝ 1 (fderiv ℝ U) := d.fderiv_right (by norm_num)
  have c : Continuous (fun s : ℝ => ((s,t) : StripPoint)) := continuous_id.prodMk continuous_const
  have a : Continuous (fun s : ℝ => fderiv ℝ U (s,t) sx) :=
    ((d.continuous_fderiv (by norm_num)).comp c).clm_apply continuous_const
  have b : Continuous (fun s : ℝ => secondAt U (s,t) sx sy) :=
    (((l.continuous_fderiv le_rfl).comp c).clm_apply continuous_const).clm_apply continuous_const
  refine cancel_parallel (a:=fun r : ℝ => U (r,t)) (b:=fun r : ℝ => fderiv ℝ U (r,t) sy)
    (v:=fun r : ℝ => fderiv ℝ U (r,t) sx) (w:=fun r : ℝ => secondAt U (r,t) sx sy)
    (d:=Real.tan t) ?_ ?_ ?_ ?_ ((b.sub (continuous_const.mul a)).intervalIntegrable _ _)
  · exact fun s _ => (d.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (p s)
  · exact fun s _ => axis_derivative d.contDiffAt sy (p s) rfl
  · have h : U (0 + mark 18,t) = U (0,t) := (k t ht).self_of_nhds
    rwa [zero_add] at h
  · exact DFunLike.congr_fun (k.fderiv_eq d t ht) sy

theorem cos_pos_rect {p : StripPoint} (hp : p ∈ rect) : 0 < Real.cos p.2 :=
  inv_pos.mp (collar_density_pos 0 hp)

theorem mixed_cont {U : StripPoint → ℝ} (d : ContDiff ℝ 2 U) :
    ContinuousOn (mixedHessian U) rect := by
  have l : ContDiff ℝ 1 (fderiv ℝ U) := d.fderiv_right (by norm_num)
  have a : Continuous (fun x => fderiv ℝ U x sx) :=
    (d.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have b : Continuous (fun x => secondAt U x sx sy) :=
    ((l.continuous_fderiv le_rfl).clm_apply continuous_const).clm_apply continuous_const
  have c : ContinuousOn (fun p : StripPoint => Real.tan p.2) rect := by
    simp only [Real.tan_eq_sin_div_cos]
    exact (Real.continuous_sin.comp continuous_snd).continuousOn.div
      (Real.continuous_cos.comp continuous_snd).continuousOn fun _ h => (cos_pos_rect h).ne'
  exact b.continuousOn.sub (c.mul a.continuousOn)

theorem mixed_integrable (g : ℝ) {U : StripPoint → ℝ} (d : ContDiff ℝ 2 U)
    {W : ℝ → ℝ} (w : Continuous W) :
    Integrable (fun p => W p.2 * mixedHessian U p) (rectangle (collar g)) := by
  have c := (w.comp (continuous_snd (X:=ℝ))).continuousOn.mul (mixed_cont d)
  rw [rectangle,Measure.prod_restrict]
  have i : IntegrableOn (fun p => W p.2 * mixedHessian U p) rect (volume.prod volume) :=
    c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact i.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem mixed_cancel {U : StripPoint → ℝ} (d : ContDiff ℝ 2 U) (k : Seam (collar g) U)
    {W : ℝ → ℝ} (w : Continuous W) :
    (∫ p, W p.2 * mixedHessian U p ∂rectangle (collar g)) = 0 := by
  rw [rectangle,integral_prod_symm _ (mixed_integrable g d w)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change (∫ s in Ioc 0 (mark 18), W t * mixedHessian U (s,t)) = 0
  rw [integral_const_mul,mixed_parallel d k (Ioc_subset_Icc_self ht),mul_zero]

theorem cutoff_cancel {U : StripPoint → ℝ} (d : ContDiff ℝ 2 U) (k : Seam (collar g) U) :
    (∫ p, _root_.deriv cutoff p.2 * orthogonalMixed U p ∂rectangle (collar g)) = 0 := by
  simp only [orthogonalMixed,←mul_assoc]
  exact mixed_cancel d k ((cutoff_smooth.continuous_deriv (by norm_num)).mul
    (Real.continuous_cos.pow 2))

#print axioms cancel_parallel
#print axioms mixed_cancel
#print axioms cutoff_cancel
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
