import WCore

/-! # Smooth fields in the closed graph

Ordinary C² regularity gives continuous first and second covariant
derivatives on each closed face, as well as continuous boundary
data on each bank. Compactness therefore supplies each L² class. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

open Hurwitz Klein.Column

private theorem affine_line {f : ℂ → ℝ} {z : ℂ} (d : DifferentiableAt ℝ f z) (w : ℂ) :
    _root_.deriv (fun t => f (along z w t)) 0 = fderiv ℝ f z w :=
  (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z w) (by simp)).deriv

private theorem partial_eq {f : ℂ → ℝ} (d : Differentiable ℝ f) (i : Bool) :
    rpartialLine i f = fun z => fderiv ℝ f z (Jet.direction i) := by
  funext z
  exact affine_line (d z) _

private theorem partial_c1 {f : ℂ → ℝ} (d : ContDiff ℝ 2 f) (i : Bool) :
    ContDiff ℝ 1 (rpartialLine i f) := by
  rw [partial_eq (d.differentiable (by norm_num))]
  have t : ContDiff ℝ 1 (fderiv ℝ f) := d.fderiv_right (by norm_num)
  exact t.clm_apply contDiff_const

private theorem second_continuous {f : ℂ → ℝ} (d : ContDiff ℝ 2 f) (i j : Bool) :
    Continuous (rpartialLine j (rpartialLine i f)) := by
  have c := partial_c1 d i
  rw [partial_eq (c.differentiable le_rfl)]
  have t : ContDiff ℝ 0 (fderiv ℝ (rpartialLine i f)) := c.fderiv_right (by norm_num)
  exact t.continuous.clm_apply continuous_const

private theorem factor_cont : Continuous factor := by unfold factor; fun_prop

private theorem log_cont (i : Bool) : Continuous (fun z : sector => logD z.val i) := by
  unfold logD
  apply Continuous.div _ (factor_cont.comp continuous_subtype_val)
  · intro z
    change factor z.val ≠ 0
    linarith only [(factor_bound (sector_radius z.property)).1]
  · cases i <;> simp <;> fun_prop

private theorem symbol_cont (i j k : Bool) :
    Continuous (fun z : sector => symbol z.val i j k) := by
  unfold symbol
  split_ifs <;> apply_rules [Continuous.add,Continuous.sub,Continuous.neg,continuous_const,log_cont]

theorem field_cont (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) :
    Continuous (fun x : Faces => P x.1 x.2.val) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (h i).continuous.comp continuous_subtype_val

theorem first_cont (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) (b : Bool) :
    Continuous (fun x : Faces => rgradient (P x.1) x.2.val b) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (factor_cont.mul (partial_c1 (h i) b).continuous).comp continuous_subtype_val

theorem second_cont (P : RealField) (h : ∀ n, ContDiff ℝ 2 (P n)) (i j : Bool) :
    Continuous (fun x : Faces => rhessianAt (P x.1) x.2.val i j) := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  exact ((factor_cont.comp continuous_subtype_val).pow 2).mul
    ((((second_continuous (h n) i j).comp continuous_subtype_val).sub
      ((symbol_cont i j false).mul ((partial_c1 (h n) false).continuous.comp continuous_subtype_val))).sub
      ((symbol_cont i j true).mul ((partial_c1 (h n) true).continuous.comp continuous_subtype_val)))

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

private def bankField (P : RealField) (l b : Bool) (p : Sides) :=
  reverse (l && b) (rtraceAt (P (bankFace p l)) (segments.wall p) b (segments.y p))

private theorem bank_cont (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) (l b : Bool) :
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

private theorem tangent_cont (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) (l : Bool) :
    Continuous (fun p : Sides =>
      tangential (P (bankFace p l)) (segments.wall p) (segments.y p)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro e
  exact (tangential_cont (h (if l then reflect false e.1 e.2.val else e.2.val)) e.1).comp
    continuous_subtype_val

private theorem in_L2 {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] {m : Measure X} [IsFiniteMeasure m]
    {f : X → ℝ} (h : Continuous f) : MemLp f 2 m :=
  h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem smooth_jet (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i)) :
    ∃ w : D, HasJet P w.val := by
  let w : Raw := ⟨(in_L2 (m:=μ) (field_cont P h)).toLp _,
    fun i => (in_L2 (m:=μ) (first_cont P h i)).toLp _,
    fun i j => (in_L2 (m:=μ) (second_cont P h i j)).toLp _,
    fun l b => (in_L2 (m:=ν) (bank_cont P h l b)).toLp _,
    fun l => (in_L2 (m:=ν) (tangent_cont P h l)).toLp _⟩
  have jet : HasJet P w := by
    refine ⟨(in_L2 (m:=μ) (field_cont P h)).coeFn_toLp,
      fun i => (in_L2 (m:=μ) (first_cont P h i)).coeFn_toLp,
      fun i j => (in_L2 (m:=μ) (second_cont P h i j)).coeFn_toLp,?_,?_,
      fun l => (in_L2 (m:=ν) (tangent_cont P h l)).coeFn_toLp⟩
    · intro b
      exact (in_L2 (m:=ν) (bank_cont P h false b)).coeFn_toLp
    · intro b
      cases b
      · exact (in_L2 (m:=ν) (bank_cont P h true false)).coeFn_toLp
      · exact (in_L2 (m:=ν) (bank_cont P h true true)).coeFn_toLp
  have hw : w ∈ D := by
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨P,h,jet⟩
  exact ⟨⟨w,hw⟩,jet⟩

#print axioms field_cont
#print axioms first_cont
#print axioms second_cont
#print axioms smooth_jet
end
end Klein.Stability.Tiles.Triangulation.Standard

