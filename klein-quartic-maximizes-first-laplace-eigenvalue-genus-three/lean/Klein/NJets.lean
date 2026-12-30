import NGlobal

/-! # Jets of forms and functions
The jet of a form in the centred frames is a continuous function on the triangles. The
product rules at the centre give three integral identities, which pass to square
integrable limits of the vector field. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
variable (s : Frames)

open private tangent from XMotion

theorem centered_deriv {z y : ℂ} (hz : ‖z‖ < 1) (hy : ‖y‖ < 1) (v : ℂ) :
    fderiv ℝ (Hurwitz.centered z).atZ y v = v*((1-(‖z‖^2:ℝ))/(1+conj z*y)^2) := by
  rw [tangent _ hy,((Hurwitz.centered z).jac hy).deriv,Motion.den,centered_phase,
    show (Hurwitz.centered z).origin = z from if_pos hz]
  push_cast; ring

theorem centered_second {z : ℂ} (hz : ‖z‖ < 1) (v w : ℂ) :
    secondAt (Hurwitz.centered z).atZ 0 v w = -2*conj z*(1-(‖z‖^2:ℝ))*v*w := by
  have c := (conformal_deck (Hurwitz.centered z)).smooth 0 zero_in
  have b := ((c.fderiv_right (m:=1) one_three).differentiableAt le_rfl).hasFDerivAt
  have e : (fun y => fderiv ℝ (Hurwitz.centered z).atZ y w) =ᶠ[𝓝 0] fun y => w*((1-(‖z‖^2:ℝ))/(1+conj z*y)^2) := by
    filter_upwards [near_disk zero_in] with y hy using centered_deriv hz hy w
  have p := (b.clm_apply (hasFDerivAt_const w 0)).fderiv
  rw [e.fderiv_eq] at p
  have d : HasDerivAt (fun y : ℂ => w*((1-(‖z‖^2:ℝ))/(1+conj z*y)^2)) (w*((1-(‖z‖^2:ℝ))*(-2*conj z))) 0 := by
    have a := (((hasDerivAt_id (0:ℂ)).const_mul (conj z)).const_add 1).pow 2
    have q := (((hasDerivAt_const (0:ℂ) ((1:ℂ)-(‖z‖^2:ℝ))).div a (by simp))).const_mul w
    refine q.congr_deriv ?_
    simp
  rw [(d.hasFDerivAt.restrictScalars ℝ).fderiv] at p
  have := DFunLike.congr_fun p v
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply,smul_eq_mul] at this
  rw [secondAt]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.zero_apply,map_zero,zero_add] at this
  rw [←this]; ring

theorem chart_near (x : Faces) {w : ℂ} (hw : ‖w‖ < 1) : s.chart x w = place x.1 ((Hurwitz.centered x.2.val).atZ w) := s.near x _ hw

/-- The form near a point, through the chart of its triangle. -/
theorem local_eq {ω : Form} (x : Faces) :
    local_ s ω x =ᶠ[𝓝 0] pull (Hurwitz.centered x.2.val).atZ (pull (place x.1) ω) := by
  filter_upwards [near_disk zero_in] with w hw
  have e : s.chart x =ᶠ[𝓝 w] place x.1 ∘ (Hurwitz.centered x.2.val).atZ := by
    filter_upwards [near_disk hw] with t ht using chart_near s x ht
  have m := (conformal_deck (Hurwitz.centered x.2.val))
  change (ω (s.chart x w)).comp (fderiv ℝ (s.chart x) w) = _
  rw [e.fderiv_eq,chart_near s x hw,fderiv_comp w (place_diffAt _ (m.inside w hw)) ((m.smooth w hw).differentiableAt (by norm_num))]
  rfl

/-- The six components. -/
def pack (w : Gauge.Flow) : Fin 6 → ℝ := ![w.x,w.y,w.xx,w.xy,w.yx,w.yy]

theorem jet_first {ω : Form} (x : Faces) (v : ℂ) : local_ s ω x 0 v = 2*factor x.2.val*pull (place x.1) ω x.2.val v := by
  have hz := x.2.property.1
  rw [(local_eq s x).self_of_nhds]
  change pull (place x.1) ω ((Hurwitz.centered x.2.val).atZ 0) (fderiv ℝ _ 0 v) = _
  rw [centered_deriv hz zero_in,(Hurwitz.centered x.2.val).zero,show (Hurwitz.centered x.2.val).origin = x.2.val from if_pos hz]
  have : v*((1-(‖x.2.val‖^2:ℝ))/(1+conj x.2.val*0)^2) = (2*factor x.2.val) • v := by
    rw [Complex.real_smul,factor]; push_cast; simp; ring
  rw [this,map_smul,smul_eq_mul]

theorem jet_second {ω : Form} (d : Smooth 1 ω) (x : Faces) (v w : ℂ) : fderiv ℝ (local_ s ω x) 0 v w =
    (2*factor x.2.val)^2*fderiv ℝ (pull (place x.1) ω) x.2.val v w+
      pull (place x.1) ω x.2.val (-2*conj x.2.val*(1-(‖x.2.val‖^2:ℝ))*v*w) := by
  have hz := x.2.property.1
  have m := conformal_deck (Hurwitz.centered x.2.val)
  have o : (Hurwitz.centered x.2.val).atZ 0 = x.2.val := (Hurwitz.centered x.2.val).zero.trans (if_pos hz)
  have dp : DifferentiableAt ℝ (pull (place x.1) ω) ((Hurwitz.centered x.2.val).atZ 0) := by
    rw [o]; exact (pull_smooth d (place_smooth x.1 hz) (place_in x.1 hz)).differentiableAt le_rfl
  rw [(local_eq s x).fderiv_eq,m.second zero_in _ dp,centered_second hz,centered_deriv hz zero_in,centered_deriv hz zero_in,o]
  have k (v : ℂ) : v*((1-(‖x.2.val‖^2:ℝ))/(1+conj x.2.val*0)^2) = (2*factor x.2.val) • v := by
    rw [Complex.real_smul,factor]; push_cast; simp; ring
  rw [k,k]; simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring

theorem flow_cont {ω : Form} (d : Smooth 1 ω) : Continuous fun x : Faces => pack (flowOf s ω x) := by
  have base (i : Face) : (Continuous fun z : sector => pull (place i) ω z.val) ∧ Continuous fun z : sector => fderiv ℝ (pull (place i) ω) z.val := by
    constructor <;> refine continuous_iff_continuousAt.mpr fun z => ?_
    · exact (pull_smooth d (place_smooth i z.property.1) (place_in i z.property.1)).continuousAt.comp continuous_subtype_val.continuousAt
    · exact ((pull_smooth d (place_smooth i z.property.1) (place_in i z.property.1)).fderiv_right (m:=0) (by simp)).continuousAt.comp
        continuous_subtype_val.continuousAt
  have fc : Continuous fun z : sector => factor z.val := (factor_smooth 0).continuous.comp continuous_subtype_val
  have a (v : ℂ) : Continuous fun x : Faces => local_ s ω x 0 v := by
    simp only [jet_first s]
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    exact (continuous_const.mul fc).mul ((base i).1.clm_apply continuous_const)
  have b (v w : ℂ) : Continuous fun x : Faces => fderiv ℝ (local_ s ω x) 0 v w := by
    simp only [jet_second s d]
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    refine (((continuous_const.mul fc).pow 2).mul (((base i).2.clm_apply continuous_const).clm_apply continuous_const)).add
      ((base i).1.clm_apply ?_)
    have a1 : Continuous fun z : sector => z.val := continuous_subtype_val
    have a2 : Continuous fun z : sector => conj z.val := Complex.continuous_conj.comp a1
    have a3 : Continuous fun z : sector => ((‖z.val‖^2:ℝ):ℂ) := Complex.continuous_ofReal.comp (a1.norm.pow 2)
    exact (((continuous_const.mul a2).mul (continuous_const.sub a3)).mul continuous_const).mul continuous_const
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (a 1).div_const 2
  · exact (a Complex.I).div_const 2
  · exact (b 1 1).div_const 4
  · exact (b 1 Complex.I).div_const 4
  · exact (b Complex.I 1).div_const 4
  · exact (b Complex.I Complex.I).div_const 4

/-! ### Products at the centre -/

theorem local_grad {f : ℂ → ℝ} (d : Regular 1 f) (x : Faces) : local_ s (fderiv ℝ f) x =ᶠ[𝓝 0] fderiv ℝ (f ∘ s.chart x) := by
  have c := s.conformal x
  filter_upwards [near_disk zero_in] with z hz using c.grad_comp hz ((d _ (c.inside z hz)).differentiableAt le_rfl)

theorem pair_place (ω η : Form) (x : Faces) : pair ω η (place x.1 x.2.val) =
    (flowOf s ω x).x*(flowOf s η x).x+(flowOf s ω x).y*(flowOf s η x).y := by
  rw [←s.center x,(s.conformal x).pair_comp zero_in,pair,factor_zero]
  simp only [flowOf,jet0,local_]; ring

theorem div_product {f : ℂ → ℝ} {ω : Form} (df : Regular 1 f) (d : Smooth 1 ω) (x : Faces) :
    divergence (times f ω) (place x.1 x.2.val) = f (place x.1 x.2.val)*((flowOf s ω x).xx+(flowOf s ω x).yy)+
      ((flowOf s (fderiv ℝ f) x).x*(flowOf s ω x).x+(flowOf s (fderiv ℝ f) x).y*(flowOf s ω x).y) := by
  have m := place_mem x
  rw [div_times ((df _ m).differentiableAt le_rfl) ((d _ m).differentiableAt le_rfl),div_flow s d,pair_place s]

theorem flow_pair {ω η : Form} (d : Smooth 1 ω) (e : Smooth 1 η) (x : Faces) :
    let a := flowOf s ω x; let b := flowOf s η x; let c := flowOf s (fderiv ℝ (pair ω η)) x
    c.x = a.xx*b.x+a.xy*b.y+a.x*b.xx+a.y*b.xy ∧ c.y = a.yx*b.x+a.yy*b.y+a.x*b.yx+a.y*b.yy := by
  have c := s.conformal x
  have h : pair ω η ∘ s.chart x =ᶠ[𝓝 0] fun z => factor z^2*(local_ s ω x z 1*local_ s η x z 1+local_ s ω x z Complex.I*local_ s η x z Complex.I) := by
    filter_upwards [near_disk zero_in] with z hz using c.pair_comp hz ω η
  have da := (local_smooth s d one_three x zero_in).differentiableAt le_rfl
  have db := (local_smooth s e one_three x zero_in).differentiableAt le_rfl
  have pa (v : ℂ) := da.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)
  have pb (v : ℂ) := db.hasFDerivAt.clm_apply (hasFDerivAt_const v 0)
  have q := ((pa 1).mul (pb 1)).add ((pa Complex.I).mul (pb Complex.I))
  have k (v : ℂ) : local_ s (fderiv ℝ (pair ω η)) x 0 v = (fderiv ℝ (local_ s ω x) 0 v 1*local_ s η x 0 1+local_ s ω x 0 1*fderiv ℝ (local_ s η x) 0 v 1+
      (fderiv ℝ (local_ s ω x) 0 v Complex.I*local_ s η x 0 Complex.I+local_ s ω x 0 Complex.I*fderiv ℝ (local_ s η x) 0 v Complex.I))/4 := by
    rw [(local_grad s (d.pair e) x).self_of_nhds,h.fderiv_eq,center_deriv q.differentiableAt,q.fderiv]
    simp; ring
  constructor <;> simp only [flowOf,jet0,k] <;> ring

theorem flow_mul {f k : ℂ → ℝ} (df : Regular 1 f) (dk : Regular 1 k) (x : Faces) :
    let c := flowOf s (fderiv ℝ (fun z => f z*k z)) x
    c.x = f (place x.1 x.2.val)*(flowOf s (fderiv ℝ k) x).x+k (place x.1 x.2.val)*(flowOf s (fderiv ℝ f) x).x ∧
    c.y = f (place x.1 x.2.val)*(flowOf s (fderiv ℝ k) x).y+k (place x.1 x.2.val)*(flowOf s (fderiv ℝ f) x).y := by
  have m := place_mem x
  have e := ((df _ m).differentiableAt le_rfl).hasFDerivAt.mul ((dk _ m).differentiableAt le_rfl).hasFDerivAt
  have k (v : ℂ) : local_ s (fderiv ℝ (fun z => f z*k z)) x 0 v = f (place x.1 x.2.val)*local_ s (fderiv ℝ k) x 0 v+k (place x.1 x.2.val)*local_ s (fderiv ℝ f) x 0 v := by
    change fderiv ℝ (fun z => f z*k z) (s.chart x 0) (fderiv ℝ (s.chart x) 0 v) = _*fderiv ℝ k (s.chart x 0) (fderiv ℝ (s.chart x) 0 v)+
      _*fderiv ℝ f (s.chart x 0) (fderiv ℝ (s.chart x) 0 v)
    rw [s.center,e.fderiv]; simp
  constructor <;> simp only [flowOf,jet0,k] <;> ring

theorem flow_symm {f : ℂ → ℝ} (d : Regular 2 f) (x : Faces) : (flowOf s (fderiv ℝ f) x).xy = (flowOf s (fderiv ℝ f) x).yx := by
  have c : ContDiffAt ℝ 2 (f ∘ s.chart x) 0 :=
    ((d _ ((s.conformal x).inside 0 zero_in)).comp 0 (((s.conformal x).smooth 0 zero_in).of_le two_three))
  simp only [flowOf,jet0,(local_grad s d.weaken x).fderiv_eq]
  exact congrArg (· /4) (second_symm c 1 Complex.I)

/-! ### The covariant Hessian on a triangle -/

theorem partial_eq {F : ℂ → ℝ} {z : ℂ} (d : DifferentiableAt ℝ F z) (j : Bool) : rpartialLine j F z = fderiv ℝ F z (Jet.direction j) :=
  (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine _ (Jet.direction j)) (by simp)).deriv

theorem partial_two {F : ℂ → ℝ} {z : ℂ} (d : ContDiffAt ℝ 2 F z) (i j : Bool) :
    rpartialLine j (rpartialLine i F) z = secondAt F z (Jet.direction j) (Jet.direction i) := by
  have e : rpartialLine i F =ᶠ[𝓝 z] fun w => fderiv ℝ F w (Jet.direction i) := by
    filter_upwards [d.eventually (by simp)] with w hw using partial_eq (hw.differentiableAt (by norm_num)) i
  have f := (d.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
  have a : DifferentiableAt ℝ (fun w => fderiv ℝ F w (Jet.direction i)) z := f.clm_apply (differentiableAt_const _)
  rw [partial_eq (e.differentiableAt_iff.mpr a),e.fderiv_eq,second_axis d]

/-- First and second derivatives in a triangle agree with the centred ones. -/
theorem chart_jet {f : ℂ → ℝ} (d : Regular 2 f) {P : RealField} (e : ∀ (i : Face) (z : ℂ), ‖z‖ < 0.4 → P i z = f (place i z)) (x : Faces) :
    let a := flowOf s (fderiv ℝ f) x; let z := x.2.val
    rgradient (P x.1) z false = a.x ∧ rgradient (P x.1) z true = a.y ∧ rhessianAt (P x.1) z false false = a.xx ∧
      rhessianAt (P x.1) z false true = a.xy ∧ rhessianAt (P x.1) z true true = a.yy := by
  have hz := x.2.property.1
  have small : ‖x.2.val‖ < 0.4 := (Hurwitz.sector_radius x.2.property).trans_lt (by norm_num)
  have near : P x.1 =ᶠ[𝓝 x.2.val] f ∘ place x.1 := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds small)] with w hw using e x.1 w hw
  have dF : ContDiffAt ℝ 2 (f ∘ place x.1) x.2.val := (d _ (place_mem x)).comp _ (place_smooth x.1 hz)
  have dP : ContDiffAt ℝ 2 (P x.1) x.2.val := dF.congr_of_eventuallyEq near
  have g1 : pull (place x.1) (fderiv ℝ f) =ᶠ[𝓝 x.2.val] fderiv ℝ (P x.1) := by
    filter_upwards [near.fderiv (𝕜:=ℝ),near_disk hz] with w h k
    rw [h]
    exact (fderiv_comp w ((d _ (place_in x.1 k)).differentiableAt (by norm_num)) (place_diffAt x.1 k)).symm
  have A (v : ℂ) : local_ s (fderiv ℝ f) x 0 v = 2*factor x.2.val*fderiv ℝ (P x.1) x.2.val v := by rw [jet_first,g1.self_of_nhds]
  have B (v w : ℂ) : fderiv ℝ (local_ s (fderiv ℝ f) x) 0 v w = (2*factor x.2.val)^2*secondAt (P x.1) x.2.val v w+
      fderiv ℝ (P x.1) x.2.val (-2*conj x.2.val*(1-(‖x.2.val‖^2:ℝ))*v*w) := by
    rw [jet_second s d.grad,g1.fderiv_eq,g1.self_of_nhds]; rfl
  have h1 := dP.differentiableAt (by norm_num)
  have fp : factor x.2.val ≠ 0 := (Radial.factor_pos hz).ne'
  have fv : (1-‖x.2.val‖^2:ℝ) = 2*factor x.2.val := by unfold factor; ring
  have re (r : ℝ) (w : ℂ) : ((r:ℂ)*w).re = r*w.re := by simp
  have C (v w : ℂ) : fderiv ℝ (P x.1) x.2.val (-2*conj x.2.val*(1-(‖x.2.val‖^2:ℝ))*v*w) =
      -4*factor x.2.val*((conj x.2.val*v*w).re*fderiv ℝ (P x.1) x.2.val 1+(conj x.2.val*v*w).im*fderiv ℝ (P x.1) x.2.val Complex.I) := by
    have : -2*conj x.2.val*(1-(‖x.2.val‖^2:ℝ))*v*w = (-4*factor x.2.val) • (conj x.2.val*v*w) := by
      have q : (1:ℂ)-(‖x.2.val‖^2:ℝ) = ((2*factor x.2.val : ℝ):ℂ) := by rw [←fv]; push_cast; ring
      rw [q,Complex.real_smul]; push_cast; ring
    rw [this,map_smul,smul_eq_mul,split (fderiv ℝ (P x.1) x.2.val) (conj x.2.val*v*w)]
  have sy := second_symm dP Complex.I 1
  intro a z
  simp only [a,z,rgradient,rhessianAt,partial_two dP,partial_eq h1,flowOf,jet0,A,B,C,Jet.direction,symbol,logD]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [sy] <;> field_simp <;> ring

#print axioms flow_cont
#print axioms flow_pair
#print axioms flow_symm
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
