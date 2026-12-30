import NLip
import NTurn

/-! # The potential of the 21 curves
The weak equation (2-Δ)Z = arclength of the 21 shortest curves has at most one Lipschitz
solution. So the solution is invariant under the 336 symmetries. Its one-sided derivatives
along the normals are measurable, bounded, and controlled by the gradient. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set Filter
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut Klein.Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Fano Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {u : UpperUniformization} {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

/-- The weak equation of the potential, against Lipschitz functions. -/
def Potential (Z : KleinCurve → ℝ) : Prop := ∀ f, Lip u f →
  (∑ i : Fin 21, ∫ s, f (curve u ref i s) ∂arc L) =
    (∫ p, inner₀ (grad (u := u) ref f p) (grad (u := u) ref Z p) ∂u.area) + 2*(∫ p, f p*Z p ∂u.area)

theorem inner_integrable {f g : KleinCurve → ℝ} (hf : Lip u f) (hg : Lip u g) :
    Integrable (fun p => inner₀ (grad (u := u) ref f p) (grad (u := u) ref g p)) u.area := by
  haveI : IsFiniteMeasure u.area := EdgeModel.finite u.data.edge
  obtain ⟨A,hA⟩ := hf.bounded ref
  obtain ⟨B,hB⟩ := hg.bounded ref
  have m : Measurable fun p => inner₀ (grad (u := u) ref f p) (grad (u := u) ref g p) :=
    Complex.measurable_re.comp ((grad_measurable ref f).mul (Complex.continuous_conj.measurable.comp (grad_measurable ref g)))
  refine (integrable_const (A*B)).mono' m.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact (inner_abs _ _).trans (mul_le_mul (hA p) (hB p) (norm_nonneg _) ((norm_nonneg _).trans (hA p)))

theorem product_integrable {f g : KleinCurve → ℝ} (hf : Lip u f) (hg : Lip u g) :
    Integrable (fun p => f p*g p) u.area := by
  haveI : IsFiniteMeasure u.area := EdgeModel.finite u.data.edge
  haveI : CompactSpace KleinCurve := surface_compact
  exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The potential is unique. -/
theorem potential_unique {Z W : KleinCurve → ℝ} (hZ : Lip u Z) (hW : Lip u W) (eZ : Potential (u := u) ref Z)
    (eW : Potential (u := u) ref W) : Z = W := by
  haveI : IsFiniteMeasure u.area := EdgeModel.finite u.data.edge
  haveI : CompactSpace KleinCurve := surface_compact
  haveI : u.area.IsOpenPosMeasure := area_open
  let D := fun p => Z p-W p
  have hD : Lip u D := hZ.sub hW
  have a := (eZ D hD).symm.trans (eW D hD)
  have g : (∫ p, inner₀ (grad (u := u) ref D p) (grad (u := u) ref Z p) ∂u.area)-
      (∫ p, inner₀ (grad (u := u) ref D p) (grad (u := u) ref W p) ∂u.area) = ∫ p, ‖grad (u := u) ref D p‖^2 ∂u.area := by
    rw [←integral_sub (inner_integrable ref hD hZ) (inner_integrable ref hD hW)]
    refine integral_congr_ae ?_
    filter_upwards [hZ.ae ref,hW.ae ref] with p x y
    have e : grad (u := u) ref D p = _ := grad_sub ref x y
    rw [←inner_self]
    conv_rhs => rw [inner₀,e,map_sub,←e]
    simp only [inner₀,mul_sub,Complex.sub_re]
  have m : (∫ p, D p*Z p ∂u.area)-(∫ p, D p*W p ∂u.area) = ∫ p, D p^2 ∂u.area := by
    rw [←integral_sub (product_integrable hD hZ) (product_integrable hD hW)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [D]; ring
  have n : 0 ≤ ∫ p, ‖grad (u := u) ref D p‖^2 ∂u.area := integral_nonneg fun _ => sq_nonneg _
  have z : ∫ p, D p^2 ∂u.area ≤ 0 := by linarith only [a,g,m,n]
  funext p
  by_contra ne
  have c : Continuous fun p => D p^2 := hD.continuous.pow 2
  have : 0 < ∫ p, D p^2 ∂u.area :=
    c.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _)
      (x := p) (pow_ne_zero 2 (sub_ne_zero.mpr ne))
  linarith only [z,this]

theorem curve_period (i : Fin 21) : Function.Periodic (curve u ref i) L := fun s => by
  have h : vertical L ∈ deck (curveFrame ref i) := curve_deck ref i
  have k := cover_deck u _ h (point s 0)
  rw [vertical_point,add_comm] at k
  exact k

/-- Integrals along closed curves do not change under shifts and reversals. -/
theorem curve_turn {f : KleinCurve → ℝ} (i : Fin 21) {ε c : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∫ s, f (curve u ref i (ε*s+c)) ∂arc L) = ∫ s, f (curve u ref i s) ∂arc L := by
  have hL := reference_pos ref
  let τ := Turn.turn hL ε c hε
  have m : MeasurePreserving τ (arc L) (arc L) := Turn.turn_preserving hL _ _ _
  rw [←m.integral_comp τ.measurableEmbedding fun s => f (curve u ref i s)]
  apply integral_congr_ae
  unfold arc
  rw [←restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨n,hn⟩ := Turn.raw_spec hL ε c s
  change _ = f (curve u ref i (Turn.turn hL ε c hε s))
  rw [Turn.turn_apply _ _ _ _ hs,hn]
  exact congrArg f ((curve_period ref i).int_mul n (ε*s+c)).symm

/-- A symmetry carries solutions to solutions. -/
theorem potential_motion {Z : KleinCurve → ℝ} (hZ : Lip u Z) (h : Potential (u := u) ref Z) (k : Symmetry.G) :
    Potential (u := u) ref (Z ∘ motion u.data.edge k) := by
  intro f hf
  let g := f ∘ motion u.data.edge (back k)
  have hg : Lip u g := hf.motion _
  have e : f = g ∘ motion u.data.edge k := funext fun p => congrArg f (back_motion u k p).symm
  have q := motion_measure u.data.edge k
  have r := h g hg
  have a : (∑ i : Fin 21, ∫ s, f (curve u ref i s) ∂arc L) = ∑ i : Fin 21, ∫ s, g (curve u ref i s) ∂arc L := by
    rw [←Equiv.sum_comp (curvePerm u ref k) fun i => ∫ s, g (curve u ref i s) ∂arc L]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [←curve_turn ref (curvePerm u ref k i) (side_or (u := u) ref k i) (c := curveShift u ref k i)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    change f _ = g _
    rw [←curve_motion,e]; rfl
  rw [a,r]
  congr 1
  · have x := integral_map (μ := u.area) q.measurable.aemeasurable
      (f := fun p => inner₀ (grad (u := u) ref g p) (grad (u := u) ref Z p))
      (by have t := q.map_eq; change u.area.map _ = u.area at t; rw [t]; exact (inner_integrable ref hg hZ).aestronglyMeasurable)
    have t := q.map_eq
    change u.area.map _ = u.area at t
    rw [t] at x
    rw [x]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [←motion_inner ref k p g Z,←e]
  · have x := integral_map (μ := u.area) q.measurable.aemeasurable (f := fun p => g p*Z p)
      (by have t := q.map_eq; change u.area.map _ = u.area at t; rw [t]; exact (product_integrable hg hZ).aestronglyMeasurable)
    have t := q.map_eq
    change u.area.map _ = u.area at t
    rw [t] at x
    rw [x]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    beta_reduce
    rw [show f p = g (motion u.data.edge k p) from congrFun e p]; rfl

/-- The potential is invariant. -/
theorem potential_invariant {Z : KleinCurve → ℝ} (hZ : Lip u Z) (h : Potential (u := u) ref Z) (k : Symmetry.G) :
    Z ∘ motion u.data.edge k = Z :=
  potential_unique ref (hZ.motion k) hZ (potential_motion ref hZ h k) h

theorem potential_slope {Z : KleinCurve → ℝ} (hZ : Lip u Z) (h : Potential (u := u) ref Z) (k : Symmetry.G) (p : KleinCurve) :
    ‖grad (u := u) ref Z (motion u.data.edge k p)‖ = ‖grad (u := u) ref Z p‖ := by
  have a := motion_inner (u := u) ref k p Z Z
  rw [potential_invariant ref hZ h k,inner_self,inner_self] at a
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a).symm

/-! ### The normal derivatives -/

theorem normal_dist (s r r' : ℝ) : dist (point s r) (point s r') = |r-r'| := by
  have a := cosh_pos r
  have b := cosh_pos r'
  have e := exp_pos s
  have k : cosh (dist (point s r) (point s r')) = cosh |r-r'| := by
    rw [UpperHalfPlane.cosh_dist,cosh_abs,cosh_sub,Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,point_re,point_im]
    have p := cosh_sq r
    have q := cosh_sq r'
    field_simp
    linear_combination (-(cosh r*cosh r'^3*exp s^2))*p-(cosh r^3*cosh r'*exp s^2)*q
  have l := cosh_le_cosh.mp k.le
  have l' := cosh_le_cosh.mp k.ge
  rw [abs_of_nonneg dist_nonneg,abs_abs] at l l'
  exact le_antisymm l l'

/-- The normals have unit speed. -/
theorem normal_speed (s r : ℝ) : ∃ v : ℂ, HasDerivAt (fun r => (point s r : ℂ)) v r ∧ ‖v‖ = (point s r).im := by
  have c := cosh_pos r
  have e := exp_pos s
  have d1 : HasDerivAt (fun r => (point s r).re) (exp s/cosh r^2) r := by
    simp only [point_re]
    refine (((hasDerivAt_sinh r).const_mul (exp s)).div (hasDerivAt_cosh r) c.ne').congr_deriv ?_
    field_simp
    linear_combination (exp s)*cosh_sq r
  have d2 : HasDerivAt (fun r => (point s r).im) (-(exp s*sinh r)/cosh r^2) r := by
    simp only [point_im]
    refine ((hasDerivAt_const r (exp s)).div (hasDerivAt_cosh r) c.ne').congr_deriv ?_
    ring
  refine ⟨((exp s/cosh r^2 : ℝ):ℂ)+((-(exp s*sinh r)/cosh r^2 : ℝ):ℂ)*Complex.I,?_,?_⟩
  · have h := d1.ofReal_comp.add (d2.ofReal_comp.mul_const Complex.I)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    exact (Complex.re_add_im (point s r : ℂ)).symm
  · rw [Complex.norm_add_mul_I,point_im,Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linear_combination (-(exp s)^2*cosh r^2)*cosh_sq r

/-- A null set of the half-plane is avoided at almost every point of almost every parallel. -/
theorem normal_null {N : Set ℂ} (h : volume N = 0) (sN : N ⊆ {w | 0 < w.im}) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᵐ r, ∀ᵐ s, (point s (σ*r) : ℂ) ∉ N := by
  have ss : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
  let Q : ℂ → ℂ := fun w => ((σ*arsinh (w.re/w.im) : ℝ):ℂ)+((Real.log (w.re^2+w.im^2)/2 : ℝ):ℂ)*Complex.I
  have dQ : DifferentiableOn ℝ Q N := by
    intro w hw
    have pw : 0 < w.im := sN hw
    have r1 : DifferentiableAt ℝ (fun w : ℂ => w.re) w := Complex.reCLM.differentiableAt
    have r2 : DifferentiableAt ℝ (fun w : ℂ => w.im) w := Complex.imCLM.differentiableAt
    have a : DifferentiableAt ℝ (fun w : ℂ => σ*arsinh (w.re/w.im)) w := by
      have q : DifferentiableAt ℝ (fun w : ℂ => w.re/w.im) w := by
        simp only [div_eq_mul_inv]
        exact r1.mul (r2.inv pw.ne')
      exact q.arsinh.const_mul σ
    have b : DifferentiableAt ℝ (fun w : ℂ => Real.log (w.re^2+w.im^2)/2) w := by
      have k : DifferentiableAt ℝ (fun w : ℂ => w.re^2+w.im^2) w := by
        simp only [pow_two]
        exact (r1.mul r1).add (r2.mul r2)
      have l := k.log (by have := pow_pos pw 2; have := sq_nonneg w.re; linarith)
      simp only [div_eq_mul_inv]
      exact l.mul_const _
    exact ((Complex.ofRealCLM.differentiableAt.comp w a).add
      ((Complex.ofRealCLM.differentiableAt.comp w b).mul_const Complex.I)).differentiableWithinAt
  have z := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) dQ h
  have val (s r : ℝ) : Q (point s (σ*r)) = (r:ℂ)+(s:ℂ)*Complex.I := by
    have c := cosh_pos (σ*r)
    have e := exp_pos s
    have t1 : (point s (σ*r) : ℂ).re/(point s (σ*r) : ℂ).im = sinh (σ*r) := by
      change (point s (σ*r)).re/(point s (σ*r)).im = _
      rw [point_re,point_im]; field_simp
    have t2 : (point s (σ*r) : ℂ).re^2+(point s (σ*r) : ℂ).im^2 = exp (2*s) := by
      change (point s (σ*r)).re^2+(point s (σ*r)).im^2 = _
      rw [point_re,point_im,two_mul,exp_add]
      field_simp
      linear_combination (-(exp s)^2)*cosh_sq (σ*r)
    simp only [Q]
    rw [t1,t2,arsinh_sinh,Real.log_exp,←mul_assoc,ss,one_mul,mul_div_cancel_left₀ _ two_ne_zero]
  have pr : ∀ᵐ p : ℝ × ℝ, (point p.2 (σ*p.1) : ℂ) ∉ N := by
    have q := Complex.volume_preserving_equiv_real_prod.symm
    have t := q.quasiMeasurePreserving.ae (measure_mono_null (s := {w | ¬ w ∉ Q '' N}) (by intro w hw; simpa using hw) z)
    filter_upwards [t] with p hp hn
    refine hp ⟨_,hn,(val p.2 p.1).trans ?_⟩
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [Measure.volume_eq_prod] at pr
  exact Measure.ae_ae_of_ae_prod pr

attribute [local irreducible] point cover coverMap

/-- A function on the quartic along the normals of a curve. -/
def across (Z : KleinCurve → ℝ) (i : Fin 21) (σ s r : ℝ) : ℝ := Z (cover u (curveFrame ref i) (point s (σ*r)))

theorem cover_cont (B : SL(2,ℝ)) : Continuous (cover u B) := by
  have e : cover u B = fun z => coverMap u (B • z) := by funext z; unfold cover coverMap; rfl
  rw [e]
  exact (coverMap_continuous u).comp (continuous_const_smul B)

theorem across_continuous {Z : KleinCurve → ℝ} (hZ : Lip u Z) (i : Fin 21) (σ : ℝ) :
    Continuous (Function.uncurry (across (u := u) ref Z i σ)) := by
  have h : Continuous fun p : ℝ × ℝ => point p.1 (σ*p.2) := (point_away σ).comp continuous_swap
  exact hZ.continuous.comp ((cover_cont (u := u) (curveFrame ref i)).comp h)

theorem unit_abs {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num

theorem across_lip {Z : KleinCurve → ℝ} (hZ : Lip u Z) (i : Fin 21) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ K : ℝ≥0, ∀ s, LipschitzWith K (across (u := u) ref Z i σ s) := by
  obtain ⟨K,h⟩ := hZ
  refine ⟨K,fun s => LipschitzWith.of_dist_le_mul fun r r' => ?_⟩
  have m (z : ℍ) : coverMap u (curveFrame ref i • z) = cover u (curveFrame ref i) z := by unfold cover coverMap; rfl
  have b := h.dist_le_mul (curveFrame ref i • point s (σ*r)) (curveFrame ref i • point s (σ*r'))
  rw [m,m,dist_smul,normal_dist,←mul_sub,abs_mul,unit_abs hσ,one_mul] at b
  exact b

theorem across_slope {Z : KleinCurve → ℝ} (hZ : Lip u Z) (i : Fin 21) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ᵐ r, ∀ᵐ s, |deriv (across (u := u) ref Z i σ s) r| ≤
      ‖grad (u := u) ref Z (cover u (curveFrame ref i) (point s (σ*r)))‖ := by
  filter_upwards [normal_null (hZ.plane (curveFrame ref i)) (fun _ h => h.1) hσ] with r hr
  filter_upwards [hr] with s hs
  let F : ℂ → ℝ := fun w => Z (u.p (realFrac (curveFrame ref i).val w))
  have y := (point s (σ*r)).im_pos
  have D : DifferentiableAt ℝ F (point s (σ*r) : ℂ) := by
    by_contra n; exact hs ⟨y,n⟩
  obtain ⟨v,hv,nv⟩ := normal_speed s (σ*r)
  have l : HasDerivAt (fun r : ℝ => σ*r) σ r := by simpa using (hasDerivAt_id r).const_mul σ
  have c : HasDerivAt (fun r => (point s (σ*r) : ℂ)) (σ • v) r := HasDerivAt.scomp r hv l
  have t := D.hasFDerivAt.comp_hasDerivAt r c
  have e : across (u := u) ref Z i σ s = F ∘ fun r => (point s (σ*r) : ℂ) :=
    funext fun r => by unfold across cover; exact congrArg (fun w => Z (u.p w)) (act_frac _ _)
  have q := slope_apply F y (σ • v)
  rw [e,t.deriv,q,grad_norm,abs_div,abs_of_pos (show 0 < ((point s (σ*r) : ℍ) : ℂ).im from y),
    div_le_iff₀ (show 0 < ((point s (σ*r) : ℍ) : ℂ).im from y)]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_smul,Real.norm_eq_abs,unit_abs hσ,one_mul,nv]
  exact le_rfl

/-- The derivatives along the normals of a curve, for a Lipschitz function. -/
def Lip.normal {Z : KleinCurve → ℝ} (hZ : Lip u Z) (i : Fin 21) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Slope (curveLift u ref i) Z (grad (u := u) ref Z) σ where
  d r s := deriv (across (u := u) ref Z i σ s) r
  measurable := by
    have h := measurable_deriv_with_param (across_continuous (u := u) ref hZ i σ)
    exact h.comp (measurable_swap (α := ℝ) (β := ℝ))
  bounded := by
    obtain ⟨K,h⟩ := across_lip ref hZ i hσ
    exact ⟨K,fun r s => norm_deriv_le_of_lipschitz (h s)⟩
  lipschitz := by
    obtain ⟨K,h⟩ := across_lip ref hZ i hσ
    exact ⟨K,K.coe_nonneg,fun s r r' => (h s).dist_le_mul r r'⟩
  deriv s := by
    obtain ⟨K,h⟩ := across_lip ref hZ i hσ
    exact (h s).ae_differentiableAt_real.mono fun r hr => hr.hasDerivAt
  gradient := (across_slope ref hZ i hσ).mono fun r hr => ae_restrict_of_ae hr

#print axioms Lip.normal
#print axioms potential_unique
#print axioms potential_invariant
end
end Klein.Core.Cylinder
