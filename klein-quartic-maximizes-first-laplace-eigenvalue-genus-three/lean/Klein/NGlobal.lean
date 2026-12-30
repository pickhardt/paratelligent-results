import NBochner

/-! # Integral identities on the quartic
Forms and functions invariant under the deck group, their jets in the chosen frames, and
the identities obtained from Stokes' theorem. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

/-- Functions invariant under the deck group. -/
def Periodic (f : ℂ → ℝ) : Prop := ∀ k ∈ gamma, ∀ z, ‖z‖ < 1 → f (k.atZ z) = f z
def Regular (n : WithTop ℕ∞) (f : ℂ → ℝ) : Prop := ∀ z, ‖z‖ < 1 → ContDiffAt ℝ n f z

theorem deriv_near {e : Bool} {φ : ℂ → ℂ} (h : Conformal e φ) {ω : Form} (dω : Smooth 1 ω) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℝ ω (φ z) := (dω _ (h.inside z hz)).differentiableAt le_rfl

namespace Invariant
variable {ω η : Form} (h : Invariant ω)
include h

theorem near {k : Motion} (hk : k ∈ gamma) {z : ℂ} (hz : ‖z‖ < 1) : pull k.atZ ω =ᶠ[𝓝 z] ω := by
  filter_upwards [near_disk hz] with w hw using h k hk w hw

theorem div (d : Smooth 1 ω) : Periodic (divergence ω) := fun k hk z hz => by
  rw [(conformal_deck k).div_comp hz ω (deriv_near (conformal_deck k) d hz)]
  exact div_congr (h.near hk hz)

theorem curl (d : Smooth 1 ω) : Periodic (curl ω) := fun k hk z hz => by
  rw [(conformal_deck k).curl_comp hz ω (deriv_near (conformal_deck k) d hz)]
  unfold Stokes.curl; rw [(h.near hk hz).fderiv_eq]; simp [sgn]

theorem pair (k : Invariant η) : Periodic (pair ω η) := fun m hm z hz => by
  rw [(conformal_deck m).pair_comp hz]
  unfold Stokes.pair; rw [h m hm z hz,k m hm z hz]

theorem star : Invariant (star ω) := fun k hk z hz => by
  rw [(conformal_deck k).star_pull hz]
  unfold Stokes.star; rw [h k hk z hz]; simp [sgn]

theorem times {f : ℂ → ℝ} (p : Periodic f) : Invariant (times f ω) := fun k hk z hz => by
  rw [Conformal.times_comp]
  unfold Stokes.times; rw [h k hk z hz,Function.comp_apply,p k hk z hz]

theorem add (k : Invariant η) : Invariant (fun z => ω z+η z) := fun m hm z hz => by
  change (ω (m.atZ z)+η (m.atZ z)).comp _ = _
  rw [ContinuousLinearMap.add_comp]
  exact congrArg₂ (· + ·) (h m hm z hz) (k m hm z hz)

theorem smul (r : ℝ) : Invariant (fun z => r • ω z) := fun m hm z hz => by
  change (r • ω (m.atZ z)).comp _ = _
  rw [ContinuousLinearMap.smul_comp]
  exact congrArg (r • ·) (h m hm z hz)
end Invariant

theorem Periodic.grad {f : ℂ → ℝ} (p : Periodic f) (d : Regular 1 f) : Invariant (fderiv ℝ f) := fun k hk z hz => by
  rw [(conformal_deck k).grad_comp hz ((d _ ((conformal_deck k).inside z hz)).differentiableAt le_rfl)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [near_disk hz] with w hw using p k hk w hw

/-! ### Smoothness -/

theorem factor2_smooth (n : WithTop ℕ∞) : ContDiff ℝ n fun z : ℂ => factor z^2 := (factor_smooth n).pow 2

section
variable {α β : Form} {f h : ℂ → ℝ}
theorem Regular.mul {n : WithTop ℕ∞} (a : Regular n f) (b : Regular n h) : Regular n (fun z => f z*h z) := fun z hz => (a z hz).mul (b z hz)
theorem Regular.grad (a : Regular 2 f) : Smooth 1 (fderiv ℝ f) := fun z hz => (a z hz).fderiv_right (m:=1) (by norm_num)
theorem Smooth.pair {n : WithTop ℕ∞} (a : Smooth n α) (b : Smooth n β) : Regular n (pair α β) := fun z hz =>
  (factor2_smooth n).contDiffAt.mul ((((a z hz).clm_apply contDiffAt_const).mul ((b z hz).clm_apply contDiffAt_const)).add
    (((a z hz).clm_apply contDiffAt_const).mul ((b z hz).clm_apply contDiffAt_const)))
theorem Smooth.div (a : Smooth 2 α) : Regular 1 (divergence α) := fun z hz => by
  have d := (a z hz).fderiv_right (m:=1) (by norm_num)
  exact (factor2_smooth 1).contDiffAt.mul (((d.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
    ((d.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
theorem Smooth.curl (a : Smooth 2 α) : Regular 1 (Stokes.curl α) := fun z hz => by
  have d := (a z hz).fderiv_right (m:=1) (by norm_num)
  exact (factor2_smooth 1).contDiffAt.mul (((d.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((d.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
theorem Smooth.star {n : WithTop ℕ∞} (a : Smooth n α) : Smooth n (star α) := fun z hz => (a z hz).clm_comp contDiffAt_const
theorem Smooth.times {n : WithTop ℕ∞} (a : Regular n f) (b : Smooth n α) : Smooth n (times f α) := fun z hz => (a z hz).smul (b z hz)
theorem Smooth.add {n : WithTop ℕ∞} (a : Smooth n α) (b : Smooth n β) : Smooth n (fun z => α z+β z) := fun z hz => (a z hz).add (b z hz)
theorem Smooth.smul {n : WithTop ℕ∞} (r : ℝ) (a : Smooth n α) : Smooth n (fun z => r • α z) := fun z hz => contDiffAt_const.smul (a z hz)
theorem Smooth.weaken (a : Smooth 2 α) : Smooth 1 α := fun z hz => (a z hz).of_le (by norm_num)
theorem Regular.weaken (a : Regular 2 f) : Regular 1 f := fun z hz => (a z hz).of_le (by norm_num)
end

/-! ### Stokes -/

/-- The divergence on a triangle is the invariant divergence. -/
theorem div_field {ω : Form} (d : Smooth 1 ω) (i : Face) {z : ℂ} (hz : ‖z‖ < 1) : divAt (field ω i) z = divergence ω (place i z) := by
  have c := conformal_place i
  rw [c.div_comp hz ω (deriv_near c d hz)]
  have dp : DifferentiableAt ℝ (pull (place i) ω) z := (pull_smooth d (place_smooth i hz) (place_in i hz)).differentiableAt le_rfl
  have df : DifferentiableAt ℝ factor z := (factor_smooth 1).contDiffAt.differentiableAt le_rfl
  have fd (v : ℂ) : fderiv ℝ factor z v = -(z.re*v.re+z.im*v.im) := by
    have a : HasFDerivAt (fun w : ℂ => ‖w‖^2) ((2:ℕ) • innerSL ℝ z) z := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have b := (a.const_sub 1).mul_const (1/2:ℝ)
    rw [show factor = fun w : ℂ => (1-‖w‖^2)*(1/2) from funext fun w => by unfold factor; ring,b.fderiv]
    have : (innerSL ℝ z) v = z.re*v.re+z.im*v.im := by
      change (v*conj z).re = _
      simp; ring
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,this,smul_eq_mul,nsmul_eq_mul]; push_cast; ring
  have q (j : Bool) : rgradient (field ω i j) z j = factor z*(-(z.re*(Jet.direction j).re+z.im*(Jet.direction j).im)*pull (place i) ω z (Jet.direction j)+
      factor z*fderiv ℝ (pull (place i) ω) z (Jet.direction j) (Jet.direction j)) := by
    have k := df.hasFDerivAt.mul (dp.hasFDerivAt.clm_apply (hasFDerivAt_const (Jet.direction j) z))
    have l := k.comp_hasDerivAt_of_eq 0 (line z (Jet.direction j)) (by simp)
    unfold rgradient
    congr 1
    refine l.deriv.trans ?_
    simp [fd]; ring
  unfold divAt
  rw [q,q,divergence]
  simp only [field,Jet.direction,Bool.false_eq_true,if_false,if_true,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im]; ring

theorem place_mem (x : Faces) : ‖place x.1 x.2.val‖ < 1 := place_in _ x.2.property.1

/-- Stokes' theorem: the integral of the divergence of an invariant form is zero. -/
theorem stokes (gauss : ChamberGauss) {ω : Form} (h : Invariant ω) (d : Smooth 1 ω) : (∫ x : Faces, divergence ω (place x.1 x.2.val) ∂μ) = 0 := by
  rw [←stokes_cut gauss h d]
  exact integral_congr_ae (.of_forall fun x => (div_field d x.1 x.2.property.1).symm)

/-! ### Jets in the chosen frames -/

/-- A conformal chart centred at every point of the triangles, which differs from the chart
of the triangle by the standard motion. -/
structure Frames where
  chart : Faces → ℂ → ℂ
  conformal : ∀ x, Conformal (item x.1).sign (chart x)
  near : ∀ x w, ‖w‖ < 1 → chart x w = place x.1 ((Hurwitz.centered x.2.val).atZ w)

theorem Frames.center (s : Frames) (x : Faces) : s.chart x 0 = place x.1 x.2.val := by
  rw [s.near x 0 (by simp),Motion.zero,show (Hurwitz.centered x.2.val).origin = x.2.val from if_pos x.2.property.1]

/-- The frames on the chambers. -/
def framesOf {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g) : Frames where
  chart := centerChart s
  conformal := conformal_center s
  near x _ hw := frame_site_at s x hw
instance {u : UpperUniformization} {g : ℝ} : CoeOut (ScalarInputs u g) Frames := ⟨framesOf⟩

/-- The charts of the triangles, recentred. -/
def standardFrames : Frames where
  chart x := place x.1 ∘ (Hurwitz.centered x.2.val).atZ
  conformal x := by
    have m := conformal_deck (Hurwitz.centered x.2.val)
    have p := conformal_place x.1
    refine ⟨fun z hz => (p.smooth _ (m.inside z hz)).comp z (m.smooth z hz),fun z hz => p.inside _ (m.inside z hz),fun z hz => ?_⟩
    obtain ⟨a,d,n⟩ := p.scale _ (m.inside z hz)
    obtain ⟨b,e,k⟩ := m.scale z hz
    refine ⟨a*direct (item x.1).sign b,fun v => ?_,?_⟩
    · rw [fderiv_comp z ((p.smooth _ (m.inside z hz)).differentiableAt (by norm_num)) ((m.smooth z hz).differentiableAt (by norm_num)),
        ContinuousLinearMap.comp_apply,d,e,direct_mul,mul_assoc]; rfl
    · rw [norm_mul,direct_norm,mul_assoc,k,n]; rfl
  near _ _ _ := rfl
variable (s : Frames)

/-- The form in the chart centred at `x`. -/
def local_ (ω : Form) (x : Faces) : Form := pull (s.chart x) ω
def flowOf (ω : Form) (x : Faces) : Gauge.Flow := jet0 (local_ s ω x)

theorem zero_in : ‖(0:ℂ)‖ < 1 := by simp

theorem local_smooth {n : WithTop ℕ∞} {ω : Form} (d : Smooth n ω) (hn : n+1 ≤ 3) (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) :
    ContDiffAt ℝ n (local_ s ω x) z := by
  have c := s.conformal x
  have k := c.smooth z hz
  exact ((d _ (c.inside z hz)).comp z (k.of_le (le_self_add.trans hn))).clm_comp (k.fderiv_right hn)

theorem local_div {ω : Form} (d : Smooth 1 ω) (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) :
    divergence ω (s.chart x z) = divergence (local_ s ω x) z :=
  (s.conformal x).div_comp hz ω (deriv_near (s.conformal x) d hz)

theorem div_flow {ω : Form} (d : Smooth 1 ω) (x : Faces) :
    divergence ω (place x.1 x.2.val) = (flowOf s ω x).xx+(flowOf s ω x).yy := by
  rw [←s.center x,local_div s d x zero_in,div_zero]; rfl

theorem local_bochner {V : Form} (d : Smooth 2 V) (x : Faces) : pull (s.chart x) (bochnerField V) =ᶠ[𝓝 0] bochnerField (local_ s V x) := by
  have c := s.conformal x
  filter_upwards [near_disk zero_in] with z hz
  have p : Regular 2 (pair V V) := d.pair d
  have e1 : pull (s.chart x) (times (curl V) (star V)) z = times (curl (local_ s V x)) (star (local_ s V x)) z := by
    rw [Conformal.times_comp]
    unfold times
    rw [Function.comp_apply,c.curl_comp hz V (deriv_near c d.weaken hz),c.star_pull hz,smul_smul,mul_right_comm,sgn_sq,one_mul]; rfl
  have e2 : pull (s.chart x) (times (divergence V) V) z = times (divergence (local_ s V x)) (local_ s V x) z := by
    rw [Conformal.times_comp]
    unfold times
    rw [Function.comp_apply,local_div s d.weaken x hz]; rfl
  have e3 : pull (s.chart x) (fderiv ℝ (pair V V)) z = fderiv ℝ (pair (local_ s V x) (local_ s V x)) z := by
    rw [c.grad_comp hz ((p _ (c.inside z hz)).differentiableAt (by norm_num))]
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [near_disk hz] with w hw using c.pair_comp hw V V
  rw [bochnerField,←e1,←e2,←e3]
  let D := fderiv ℝ (s.chart x) z
  let y := s.chart x z
  change (times (divergence V) V y+times (curl V) (star V) y+(-(1/2):ℝ) • fderiv ℝ (pair V V) y).comp D =
    ((times (divergence V) V y).comp D+(times (curl V) (star V) y).comp D)+(-(1/2):ℝ) • (fderiv ℝ (pair V V) y).comp D
  rw [ContinuousLinearMap.add_comp,ContinuousLinearMap.smul_comp,ContinuousLinearMap.add_comp]

/-- The square of the norm of the first jet, less the terms of the decomposition. -/
def defectOf (w : Gauge.Flow) : ℝ := (w.xx+w.yy)^2+(w.xy-w.yx)^2+2*(w.x^2+w.y^2)-
      (w.x^2+w.y^2+w.xx^2+w.xy^2+w.yx^2+w.yy^2)

/-- Bochner's formula for vector fields, integrated over the quartic. -/
theorem bochner_integral (gauss : ChamberGauss) {V : Form} (h : Invariant V) (d : Smooth 2 V) : (∫ x : Faces, defectOf (flowOf s V x) ∂μ) = 0 := by
  have p : Regular 2 (pair V V) := d.pair d
  have inv : Invariant (bochnerField V) := ((h.times (h.div d.weaken)).add (h.star.times (h.curl d.weaken))).add
    ((Periodic.grad (h.pair h) p.weaken).smul (-(1/2)))
  have sm : Smooth 1 (bochnerField V) := ((Smooth.times d.div d.weaken).add (Smooth.times d.curl d.weaken.star)).add (p.grad.smul (-(1/2)))
  rw [←stokes gauss inv sm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have c := s.conformal x
  have a := local_smooth s d (by rw [two_add_one_eq_three]) x zero_in
  have pp : ContDiffAt ℝ 2 (pair (local_ s V x) (local_ s V x)) 0 :=
    (factor2_smooth 2).contDiffAt.mul ((((a).clm_apply contDiffAt_const).mul (a.clm_apply contDiffAt_const)).add
      ((a.clm_apply contDiffAt_const).mul (a.clm_apply contDiffAt_const)))
  change _ = divergence (bochnerField V) (place x.1 x.2.val)
  rw [←s.center x,local_div s sm x zero_in,show local_ s (bochnerField V) x = pull (s.chart x) (bochnerField V) from rfl,
    div_congr (local_bochner s d x),bochner_center a pp]; rfl

#print axioms stokes
#print axioms bochner_integral
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
