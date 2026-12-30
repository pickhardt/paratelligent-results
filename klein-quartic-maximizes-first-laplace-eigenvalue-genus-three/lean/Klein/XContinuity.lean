import XRaw
/-! Smooth fields have continuous normal and tangent representatives. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

open Hurwitz Klein.Column

private theorem affine_line {f : ℂ → ℝ} {z : ℂ} (d : DifferentiableAt ℝ f z) (w : ℂ) :
    _root_.deriv (fun t => f (along z w t)) 0 = fderiv ℝ f z w :=
  (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z w) (by simp)).deriv

private theorem factor_cont : Continuous factor := by unfold factor; fun_prop
private theorem pt_cont (s : Wall) : Continuous (pt s) := by
  unfold pt
  fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
    Slice.arc,Slice.spiral] <;> fun_prop

private theorem dir_cont (s : Wall) : Continuous (dir s) := by
  unfold dir
  fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
    Slice.arc,Slice.spiral] <;> fun_prop

private theorem tangential_cont {f : ℂ → ℝ} (h : ContDiff ℝ 2 f) (s : Wall) :
    Continuous (tangential f s) := by
  have c : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have e : tangential f s =
      fun y => factor (pt s y) * fderiv ℝ f (pt s y) (-Complex.I * dir s y) := by
    funext y
    rw [tangential,affine_line (h.differentiable (by norm_num) _)]
  rw [e]
  exact (factor_cont.comp (pt_cont s)).mul
    ((c.continuous.comp (pt_cont s)).clm_apply (continuous_const.mul (dir_cont s)))

private theorem trace_cont {f : ℂ → ℝ} (h : ContDiff ℝ 2 f) (s : Wall) (b : Bool) :
    Continuous (rtraceAt f s b) := by
  cases b
  · exact h.continuous.comp (pt_cont s)
  · have c : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
    have e : rtraceAt f s true =
        fun y => Atlas.scale s y * fderiv ℝ f (pt s y) (dir s y) := by
      funext y
      simp only [rtraceAt,if_true,affine_line (h.differentiable (by norm_num) _)]
    rw [e]
    have k : Continuous (Atlas.scale s) := by
      unfold Atlas.scale
      split_ifs
      · exact factor_cont.comp (pt_cont s)
      · exact (factor_cont.comp (pt_cont s)).neg
    exact k.mul ((c.continuous.comp (pt_cont s)).clm_apply (dir_cont s))

def bankField (P : RealField) (l b : Bool) (p : Sides) :=
  reverse (l && b) (rtraceAt (P (bankFace p l)) (segments.wall p) b (segments.y p))

theorem bank_cont (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) (l b : Bool) :
    Continuous (bankField P l b) := by
  apply continuous_prod_of_discrete_left.mpr
  intro e
  have v := trace_cont (h (if l then reflect false e.1 e.2.val else e.2.val)) e.1 b
  have t : Continuous fun y : Atlas.interval =>
      rtraceAt (P (if l then reflect false e.1 e.2.val else e.2.val)) e.1 b y.val :=
    v.comp continuous_subtype_val
  cases l <;> cases b
  · exact t
  · exact t
  · exact t
  · exact t.neg

theorem tangent_cont (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) (l : Bool) :
    Continuous (fun p : Sides =>
      tangential (P (bankFace p l)) (segments.wall p) (segments.y p)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro e
  exact (tangential_cont (h (if l then reflect false e.1 e.2.val else e.2.val)) e.1).comp
    continuous_subtype_val

#print axioms bank_cont
#print axioms tangent_cont
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
