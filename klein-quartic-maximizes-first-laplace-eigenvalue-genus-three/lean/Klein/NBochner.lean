import NCalculus

/-! # Stokes and Bochner for invariant forms
The integral of the divergence of an invariant form over the quartic is zero. Bochner's
formula for a vector field is Stokes' theorem for one explicit field, whose divergence is
computed at the centre of a chart. The curvature enters through the second derivative of
the metric. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

theorem near_disk {z : ℂ} (hz : ‖z‖ < 1) : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 := continuousAt_id.norm.eventually (gt_mem_nhds hz)

/-! ### Product rules -/

theorem factor_square (z : ℂ) : HasFDerivAt (fun w => factor w^2) ((-2*factor z) • innerSL ℝ z) z := by
  have a : HasFDerivAt (fun w : ℂ => ‖w‖^2) ((2:ℕ) • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have c := (a.const_sub 1).mul_const (1/2:ℝ)
  have b := c.mul c
  have e : (fun w => factor w^2) = fun w : ℂ => ((1-‖w‖^2)*(1/2))*((1-‖w‖^2)*(1/2)) := by funext w; unfold factor; ring
  rw [e]
  refine b.congr_fderiv ?_
  ext v; simp [factor]; ring

theorem times_deriv {f : ℂ → ℝ} {α : Form} {z : ℂ} (df : DifferentiableAt ℝ f z) (dα : DifferentiableAt ℝ α z) (v w : ℂ) :
    fderiv ℝ (times f α) z v w = f z*fderiv ℝ α z v w+fderiv ℝ f z v*α z w := by
  have := (df.hasFDerivAt.smul dα.hasFDerivAt).fderiv
  rw [show times f α = fun y => f y • α y from rfl,this]; simp

theorem div_times {f : ℂ → ℝ} {α : Form} {z : ℂ} (df : DifferentiableAt ℝ f z) (dα : DifferentiableAt ℝ α z) :
    divergence (times f α) z = f z*divergence α z+pair (fderiv ℝ f) α z := by
  rw [divergence,divergence,pair,times_deriv df dα,times_deriv df dα]; ring

theorem star_deriv {α : Form} {z : ℂ} (dα : DifferentiableAt ℝ α z) (v w : ℂ) :
    fderiv ℝ (star α) z v w = fderiv ℝ α z v (Complex.I*w) := by
  have := (dα.hasFDerivAt.clm_comp (hasFDerivAt_const ((ContinuousLinearMap.mul ℝ ℂ) Complex.I) z)).fderiv
  rw [show star α = fun y => (α y).comp ((ContinuousLinearMap.mul ℝ ℂ) Complex.I) from rfl,this]; simp

theorem div_star {α : Form} {z : ℂ} (dα : DifferentiableAt ℝ α z) : divergence (star α) z = curl α z := by
  rw [divergence,curl,star_deriv dα,star_deriv dα,Complex.I_mul_I,map_neg,mul_one]; ring

theorem div_add {α β : Form} {z : ℂ} (dα : DifferentiableAt ℝ α z) (dβ : DifferentiableAt ℝ β z) :
    divergence (fun w => α w+β w) z = divergence α z+divergence β z := by
  rw [divergence,divergence,divergence,fderiv_add dα dβ]; simp; ring

theorem div_smul {α : Form} {z : ℂ} (r : ℝ) (dα : DifferentiableAt ℝ α z) :
    divergence (fun w => r • α w) z = r*divergence α z := by
  rw [divergence,divergence,fderiv_const_smul dα]; simp; ring

theorem div_congr {α β : Form} {z : ℂ} (h : α =ᶠ[𝓝 z] β) : divergence α z = divergence β z := by
  rw [divergence,divergence,h.fderiv_eq]

theorem apply_deriv {α : Form} {z : ℂ} (dα : DifferentiableAt ℝ α z) (v w : ℂ) :
    fderiv ℝ (fun y => α y v) z w = fderiv ℝ α z w v := by
  have := (dα.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  rw [this]; simp

/-! ### At the centre -/

theorem factor_zero : factor 0 = 1/2 := by simp [factor]

theorem center_deriv {h : ℂ → ℝ} (d : DifferentiableAt ℝ h 0) (v : ℂ) :
    fderiv ℝ (fun z => factor z^2*h z) 0 v = fderiv ℝ h 0 v/4 := by
  rw [((factor_square 0).mul d.hasFDerivAt).fderiv]; simp [factor_zero]; ring

theorem center_laplace {h : ℂ → ℝ} (d : ContDiffAt ℝ 2 h 0) :
    divergence (fderiv ℝ (fun z => factor z^2*h z)) 0 = -h 0/2+(secondAt h 0 1 1+secondAt h 0 Complex.I Complex.I)/16 := by
  have e : fderiv ℝ (fun z => factor z^2*h z) =ᶠ[𝓝 0] fun z => factor z^2 • fderiv ℝ h z+h z • ((-2*factor z) • innerSL ℝ z) := by
    filter_upwards [d.eventually (by simp)] with z hz
    exact ((factor_square z).mul (hz.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have d1 := d.differentiableAt (by norm_num)
  have d2 := ((d.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl)
  have f1 : DifferentiableAt ℝ factor 0 := (factor_smooth 1).contDiffAt.differentiableAt le_rfl
  have a := (factor_square 0).smul d2.hasFDerivAt
  have b := d1.hasFDerivAt.smul ((f1.hasFDerivAt.const_mul (-2)).smul (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ).hasFDerivAt)
  rw [div_congr e,divergence,(a.add b).fderiv]
  simp [factor_zero,secondAt]; ring

/-- The values and derivatives of a form at the centre, in an orthonormal frame. -/
def jet0 (α : Form) : Gauge.Flow :=
  ⟨α 0 1/2,α 0 Complex.I/2,fderiv ℝ α 0 1 1/4,fderiv ℝ α 0 1 Complex.I/4,fderiv ℝ α 0 Complex.I 1/4,fderiv ℝ α 0 Complex.I Complex.I/4⟩

theorem div_zero (α : Form) : divergence α 0 = (jet0 α).xx+(jet0 α).yy := by
  rw [divergence,factor_zero]; simp only [jet0]; ring
theorem curl_zero (α : Form) : curl α 0 = (jet0 α).xy-(jet0 α).yx := by
  rw [curl,factor_zero]; simp only [jet0]; ring

/-- The field whose divergence is Bochner's integrand. -/
def bochnerField (α : Form) : Form := fun z =>
  (times (divergence α) α z+times (curl α) (star α) z)+(-(1/2):ℝ) • fderiv ℝ (pair α α) z

theorem bochner_center {α : Form} (d : ContDiffAt ℝ 2 α 0) (dp : ContDiffAt ℝ 2 (pair α α) 0) :
    let w := jet0 α
    divergence (bochnerField α) 0 = (w.xx+w.yy)^2+(w.xy-w.yx)^2+2*(w.x^2+w.y^2)-
      (w.x^2+w.y^2+w.xx^2+w.xy^2+w.yx^2+w.yy^2) := by
  have dα := d.differentiableAt (by norm_num)
  have d2 := (d.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have ev (v w : ℂ) : HasFDerivAt (fun z => fderiv ℝ α z v w)
      (((fderiv ℝ (fderiv ℝ α) 0).flip v).flip w) 0 := by
    have a := (d2.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)).clm_apply (hasFDerivAt_const w 0)
    refine a.congr_fderiv ?_
    ext t; simp
  have D : divergence α = fun z => factor z^2*(fderiv ℝ α z 1 1+fderiv ℝ α z Complex.I Complex.I) := rfl
  have C : curl α = fun z => factor z^2*(fderiv ℝ α z 1 Complex.I-fderiv ℝ α z Complex.I 1) := rfl
  have h1 := (ev 1 1).add (ev Complex.I Complex.I)
  have h2 := (ev 1 Complex.I).sub (ev Complex.I 1)
  have dD : DifferentiableAt ℝ (divergence α) 0 := (factor_square 0).differentiableAt.mul h1.differentiableAt
  have dC : DifferentiableAt ℝ (curl α) 0 := (factor_square 0).differentiableAt.mul h2.differentiableAt
  have eD (v : ℂ) : fderiv ℝ (divergence α) 0 v = (secondAt α 0 v 1 1+secondAt α 0 v Complex.I Complex.I)/4 := by
    rw [D,center_deriv h1.differentiableAt,h1.fderiv]; simp [secondAt]
  have eC (v : ℂ) : fderiv ℝ (curl α) 0 v = (secondAt α 0 v 1 Complex.I-secondAt α 0 v Complex.I 1)/4 := by
    rw [C,center_deriv h2.differentiableAt,h2.fderiv]; simp [secondAt]
  have dS : DifferentiableAt ℝ (star α) 0 := dα.clm_comp (differentiableAt_const _)
  have dt1 : DifferentiableAt ℝ (times (divergence α) α) 0 := dD.smul dα
  have dt2 : DifferentiableAt ℝ (times (curl α) (star α)) 0 := dC.smul dS
  have dt3 : DifferentiableAt ℝ (fderiv ℝ (pair α α)) 0 := (dp.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have dh : ContDiffAt ℝ 2 (fun z => α z 1*α z 1+α z Complex.I*α z Complex.I) 0 :=
    ((d.clm_apply contDiffAt_const).mul (d.clm_apply contDiffAt_const)).add ((d.clm_apply contDiffAt_const).mul (d.clm_apply contDiffAt_const))
  have sq (w v : ℂ) : secondAt (fun z => α z w*α z w) 0 v v = 2*(fderiv ℝ α 0 v w^2+α 0 w*secondAt α 0 v v w) := by
    have e : fderiv ℝ (fun z => α z w*α z w) =ᶠ[𝓝 0] fun z => (2*α z w) • (fderiv ℝ α z).flip w := by
      filter_upwards [d.eventually (by simp)] with z hz
      have k := (hz.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const w z)
      rw [(k.mul k).fderiv]; ext t; simp; ring
    have k := dα.hasFDerivAt.clm_apply (hasFDerivAt_const w 0)
    have l : HasFDerivAt (fun z => (fderiv ℝ α z).flip w)
        (((ContinuousLinearMap.apply ℝ ℝ w).compL ℝ ℂ (ℂ →L[ℝ] ℝ) ℝ).comp (fderiv ℝ (fderiv ℝ α) 0)) 0 := by
      have := ((ContinuousLinearMap.apply ℝ ℝ w).compL ℝ ℂ (ℂ →L[ℝ] ℝ) ℝ).hasFDerivAt.comp 0 d2.hasFDerivAt
      exact this
    rw [secondAt,e.fderiv_eq,((k.const_mul 2).smul l).fderiv]
    simp [secondAt]; ring
  have add : secondAt (fun z => α z 1*α z 1+α z Complex.I*α z Complex.I) 0 =
      fun v => (secondAt (fun z => α z 1*α z 1) 0 v+secondAt (fun z => α z Complex.I*α z Complex.I) 0 v) := by
    have c (w : ℂ) : ContDiffAt ℝ 2 (fun z => α z w*α z w) 0 := (d.clm_apply contDiffAt_const).mul (d.clm_apply contDiffAt_const)
    have e : fderiv ℝ (fun z => α z 1*α z 1+α z Complex.I*α z Complex.I) =ᶠ[𝓝 0]
        fun z => fderiv ℝ (fun z => α z 1*α z 1) z+fderiv ℝ (fun z => α z Complex.I*α z Complex.I) z := by
      filter_upwards [(c 1).eventually (by simp),(c Complex.I).eventually (by simp)] with z h k
      exact fderiv_add (h.differentiableAt (by norm_num)) (k.differentiableAt (by norm_num))
    have q (w : ℂ) := ((c w).fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
    funext v w
    rw [secondAt,e.fderiv_eq,fderiv_add (q 1) (q Complex.I)]; rfl
  have lap := center_laplace dh
  rw [add] at lap
  simp only [Pi.add_apply] at lap
  rw [sq,sq,sq,sq] at lap
  have s12 : secondAt α 0 Complex.I 1 = secondAt α 0 1 Complex.I := second_symm d _ _
  intro w
  unfold bochnerField
  rw [div_add (dt1.add dt2) (dt3.const_smul (-(1/2):ℝ)),div_add dt1 dt2,div_smul _ dt3,div_times dD dα,div_times dC dS,div_star dα,
    show divergence (fderiv ℝ (pair α α)) 0 = _ from lap,div_zero,curl_zero,pair,pair,eD,eD,eC,eC,factor_zero,star_apply,star_apply,
    mul_one,Complex.I_mul_I,map_neg,s12]
  simp only [w,jet0]; ring

#print axioms bochner_center
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
