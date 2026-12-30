import NKlein

/-! # Lipschitz functions on the quartic and their gradients
A function on the quartic is Lipschitz if its lift to the half-plane is Lipschitz for the
hyperbolic distance. Its gradient is read in the half-plane. By Rademacher's theorem it is
the derivative at almost every point. Truncations of Lipschitz functions are Lipschitz, with
the truncated gradient, and the symmetries of the quartic preserve inner products of gradients. -/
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

/-! ### The gradient in the half-plane -/

/-- The gradient `a` of a function on the half-plane, in the frame dz/y: its derivative in
the direction ξ is `Re (a ξ / y)`. -/
def slopeAt (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  (z.im:ℂ)*((fderiv ℝ F z 1 : ℂ)-(fderiv ℝ F z Complex.I : ℂ)*Complex.I)

theorem linear_split (A : ℂ →L[ℝ] ℝ) (ξ : ℂ) : A ξ = ξ.re*A 1+ξ.im*A Complex.I := by
  have e : ξ = ξ.re • (1:ℂ)+ξ.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add,map_smul,map_smul]; rfl

theorem slope_apply (F : ℂ → ℝ) {z : ℂ} (h : 0 < z.im) (ξ : ℂ) :
    fderiv ℝ F z ξ = (slopeAt F z*ξ).re/z.im := by
  rw [linear_split,slopeAt,eq_div_iff h.ne']
  simp [Complex.mul_re,Complex.mul_im]; ring

theorem slope_congr {F G : ℂ → ℝ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) : slopeAt F z = slopeAt G z := by
  rw [slopeAt,slopeAt,h.fderiv_eq]

/-- The chain rule for a local diffeomorphism, without differentiability of the function. -/
theorem fderiv_change {F : ℂ → ℝ} {T S : ℂ → ℂ} {z : ℂ} {T' : ℂ →L[ℝ] ℂ} (hT : HasFDerivAt T T' z)
    (hS : DifferentiableAt ℝ S (T z)) (b : S (T z) = z) (inv : T ∘ S =ᶠ[𝓝 (T z)] id) :
    fderiv ℝ (F ∘ T) z = (fderiv ℝ F (T z)).comp T' := by
  by_cases h : DifferentiableAt ℝ F (T z)
  · exact (h.hasFDerivAt.comp z hT).fderiv
  · have n : ¬ DifferentiableAt ℝ (F ∘ T) z := fun d => h (by
      have k : DifferentiableAt ℝ ((F ∘ T) ∘ S) (T z) := DifferentiableAt.comp _ (by rwa [b]) hS
      exact k.congr_of_eventuallyEq (inv.mono fun w hw => by
        simp only [Function.comp_apply,id] at hw ⊢; rw [hw]))
    rw [fderiv_zero_of_not_differentiableAt h,fderiv_zero_of_not_differentiableAt n]; rfl

theorem upper_nhds {z : ℂ} (h : 0 < z.im) : {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
  (isOpen_lt continuous_const Complex.continuous_im).mem_nhds h

/-- The phase by which a real Möbius map turns a gradient. -/
def phase (M : SL(2,ℝ)) (z : ℂ) : ℂ :=
  1/((M.val 1 0 : ℝ)*z+(M.val 1 1 : ℝ))^2*(‖((M.val 1 0 : ℝ):ℂ)*z+(M.val 1 1 : ℝ)‖^2 : ℝ)

theorem phase_norm (M : SL(2,ℝ)) {z : ℂ} (h : 0 < z.im) : ‖phase M z‖ = 1 := by
  have n := norm_pos_iff.mpr (frac_den M h)
  rw [phase,norm_mul,norm_div,norm_pow,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

theorem slope_frac (F : ℂ → ℝ) (M : SL(2,ℝ)) {z : ℂ} (h : 0 < z.im) :
    slopeAt (F ∘ realFrac M.val) z = slopeAt F (realFrac M.val z)*phase M z := by
  have hw := frac_pos M h
  have back : realFrac (M⁻¹).val (realFrac M.val z) = z := by
    have := frac_mul M⁻¹ M ⟨z,h⟩
    rw [inv_mul_cancel] at this
    change _ = realFrac (M⁻¹).val (realFrac M.val z) at this
    rw [←this]; simp [realFrac]
  have inv : realFrac M.val ∘ realFrac (M⁻¹).val =ᶠ[𝓝 (realFrac M.val z)] id := by
    filter_upwards [upper_nhds hw] with w hw
    have := frac_mul M M⁻¹ ⟨w,hw⟩
    rw [mul_inv_cancel] at this
    change _ = realFrac M.val (realFrac (M⁻¹).val w) at this
    rw [Function.comp_apply,←this]; simp [realFrac]
  have d := (frac_deriv M h).hasFDerivAt.restrictScalars ℝ
  have e := fderiv_change (F := F) d ((frac_deriv M⁻¹ hw).differentiableAt.restrictScalars ℝ) back inv
  have n := (norm_pos_iff.mpr (frac_den M h)).ne'
  rw [slopeAt,e,slopeAt,phase,frac_im]
  set a : ℂ := 1/((M.val 1 0 : ℝ)*z+(M.val 1 1 : ℝ))^2
  set A := fderiv ℝ F (realFrac M.val z)
  have v (ξ : ℂ) : (A.comp (ContinuousLinearMap.restrictScalars ℝ ((1 : ℂ →L[ℂ] ℂ).smulRight a))) ξ = A (ξ*a) := by
    simp
  rw [v,v,one_mul,linear_split A a,linear_split A (Complex.I*a)]
  set D := ‖((M.val 1 0 : ℝ):ℂ)*z+(M.val 1 1 : ℝ)‖
  have c : ((z.im/D^2 : ℝ):ℂ)*((D^2 : ℝ):ℂ) = z.im := by
    rw [←Complex.ofReal_mul,div_mul_cancel₀ _ (pow_ne_zero 2 n)]
  rw [show ((z.im/D^2 : ℝ):ℂ)*(((A 1:ℝ):ℂ)-((A Complex.I:ℝ):ℂ)*Complex.I)*(a*((D^2 : ℝ):ℂ)) =
    (((z.im/D^2 : ℝ):ℂ)*((D^2 : ℝ):ℂ))*((((A 1:ℝ):ℂ)-((A Complex.I:ℝ):ℂ)*Complex.I)*a) by ring,c]
  congr 1
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im]; try ring
  · simp [Complex.mul_re,Complex.mul_im]; ring

theorem slope_mirror (F : ℂ → ℝ) (z : ℂ) :
    slopeAt (F ∘ fun w => -conj w) z = -conj (slopeAt F (-conj z)) := by
  have d : HasFDerivAt (fun w : ℂ => -conj w) (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) z :=
    (Complex.conjCLE.hasFDerivAt (x := z)).neg
  have d' : HasFDerivAt (fun w : ℂ => -conj w) (-(Complex.conjCLE : ℂ →L[ℝ] ℂ)) (-conj z) :=
    (Complex.conjCLE.hasFDerivAt (x := -conj z)).neg
  have e := fderiv_change (F := F) d d'.differentiableAt (by simp) (Eventually.of_forall fun w => by simp)
  rw [slopeAt,e,slopeAt]
  set A := fderiv ℝ F (-conj z)
  have v1 : (A.comp (-(Complex.conjCLE : ℂ →L[ℝ] ℂ))) 1 = -A 1 := by simp
  have v2 : (A.comp (-(Complex.conjCLE : ℂ →L[ℝ] ℂ))) Complex.I = A Complex.I := by simp
  rw [v1,v2]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-! ### Functions on the quartic -/
variable {u : UpperUniformization} {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

/-- The gradient of a function on the quartic. -/
def grad (f : KleinCurve → ℝ) (p : KleinCurve) : ℂ := slopeAt (f ∘ u.p) (over ref u p)

variable (u) in
/-- Lipschitz functions, for the hyperbolic distance in the half-plane. -/
def Lip (f : KleinCurve → ℝ) : Prop := ∃ K : ℝ≥0, LipschitzWith K fun z : ℍ => f (coverMap u z)

theorem grad_measurable (f : KleinCurve → ℝ) : Measurable (grad (u := u) ref f) := by
  have m := over_measurable (u := u) ref
  have a (v : ℂ) : Measurable fun p => fderiv ℝ (f ∘ u.p) (over ref u p) v :=
    (measurable_fderiv_apply_const ℝ (f ∘ u.p) v).comp m
  unfold grad slopeAt
  exact (Complex.measurable_ofReal.comp (Complex.measurable_im.comp m)).mul
    ((Complex.measurable_ofReal.comp (a 1)).sub ((Complex.measurable_ofReal.comp (a Complex.I)).mul_const _))

/-- A map of the quartic that lifts to an isometry of the half-plane turns gradients
by a phase, with a conjugation if it reverses orientation. -/
theorem grad_lift {T : KleinCurve → KleinCurve} {M : SL(2,ℝ)} {b : Bool}
    (h : ∀ z : ℍ, T (u.p z) = u.p (M • flipBy b z : ℍ)) (p : KleinCurve) :
    ∃ e : ℂ, ‖e‖ = 1 ∧ ((∀ f, grad (u := u) ref (f ∘ T) p = grad (u := u) ref f (T p)*e) ∨
      ∀ f, grad (u := u) ref (f ∘ T) p = conj (grad (u := u) ref f (T p)*e)) := by
  set z := over ref u p with hz
  have zp : u.p z = p := over_cover ref p
  have fib : cover u 1 (M • flipBy b z) = cover u 1 (over ref u (T p)) := by
    unfold cover
    rw [one_smul,one_smul,←h z,zp]
    exact (over_cover ref (T p)).symm
  obtain ⟨g,hg,e⟩ := cover_fiber u 1 _ _ fib
  have law (w : ℍ) : T (u.p w) = u.p ((g*M) • flipBy b w : ℍ) := by
    have k := cover_deck u 1 hg (M • flipBy b w)
    unfold cover at k
    rw [one_smul,one_smul] at k
    rw [h,mul_smul,k]
  have e' : (g*M) • flipBy b z = over ref u (T p) := by rw [mul_smul]; exact e
  cases b with
  | true =>
    refine ⟨phase (g*M) z,phase_norm _ z.im_pos,.inl fun f => ?_⟩
    have ev : (f ∘ T) ∘ u.p =ᶠ[𝓝 (z:ℂ)] (f ∘ u.p) ∘ realFrac (g*M).val := by
      filter_upwards [upper_nhds z.im_pos] with w hw
      have := law ⟨w,hw⟩
      simp only [Function.comp_apply]
      refine congrArg f (this.trans (congrArg u.p ?_))
      exact act_frac (g*M) ⟨w,hw⟩
    rw [grad,slope_congr ev,slope_frac _ _ z.im_pos,grad,←e']
    rw [show ((((g*M) • flipBy true z : ℍ)):ℂ) = realFrac (g*M).val z from act_frac (g*M) z]
  | false =>
    have mz : 0 < (-conj (z:ℂ)).im := (mirror z).im_pos
    refine ⟨-phase (g*M) (-conj (z:ℂ)),by rw [norm_neg,phase_norm _ mz],.inr fun f => ?_⟩
    have ev : (f ∘ T) ∘ u.p =ᶠ[𝓝 (z:ℂ)] ((f ∘ u.p) ∘ realFrac (g*M).val) ∘ fun w => -conj w := by
      filter_upwards [upper_nhds z.im_pos] with w hw
      have := law ⟨w,hw⟩
      simp only [Function.comp_apply]
      refine congrArg f (this.trans (congrArg u.p ?_))
      exact act_frac (g*M) (mirror ⟨w,hw⟩)
    rw [grad,slope_congr ev,slope_mirror,slope_frac _ _ mz,grad,←e',mul_neg,map_neg]
    rw [show ((((g*M) • flipBy false z : ℍ)):ℂ) = realFrac (g*M).val (-conj (z:ℂ)) from act_frac (g*M) (mirror z)]

theorem inner_turn {e : ℂ} (h : ‖e‖ = 1) (a b : ℂ) : inner₀ (a*e) (b*e) = inner₀ a b := by
  have k : e*conj e = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; simp
  rw [inner₀,inner₀,map_mul,show a*e*(conj b*conj e) = a*conj b*(e*conj e) by ring,k,mul_one]

theorem inner_conj (a b : ℂ) : inner₀ (conj a) (conj b) = inner₀ a b := by
  rw [inner₀,inner₀,←map_mul,Complex.conj_re]

theorem lift_inner {T : KleinCurve → KleinCurve} {M : SL(2,ℝ)} {b : Bool}
    (h : ∀ z : ℍ, T (u.p z) = u.p (M • flipBy b z : ℍ)) (p : KleinCurve) (f g : KleinCurve → ℝ) :
    inner₀ (grad (u := u) ref (f ∘ T) p) (grad (u := u) ref (g ∘ T) p) =
      inner₀ (grad (u := u) ref f (T p)) (grad (u := u) ref g (T p)) := by
  obtain ⟨e,n,a|a⟩ := grad_lift ref h p
  · rw [a,a,inner_turn n]
  · rw [a,a,inner_conj,inner_turn n]

theorem motion_lift (k : Symmetry.G) : ∃ (M : SL(2,ℝ)) (b : Bool), ∀ z : ℍ,
    motion u.data.edge k (u.p z) = u.p (M • flipBy b z : ℍ) :=
  ⟨_,_,fun z => motion_half u (DeckFrame.frame_named k) z⟩

/-- The symmetries preserve the inner products of gradients. -/
theorem motion_inner (k : Symmetry.G) (p : KleinCurve) (f g : KleinCurve → ℝ) :
    inner₀ (grad (u := u) ref (f ∘ motion u.data.edge k) p) (grad (u := u) ref (g ∘ motion u.data.edge k) p) =
      inner₀ (grad (u := u) ref f (motion u.data.edge k p)) (grad (u := u) ref g (motion u.data.edge k p)) := by
  obtain ⟨M,b,h⟩ := motion_lift (u := u) k
  exact lift_inner ref h p f g

/-- The length of the gradient does not depend on the lift. -/
theorem grad_norm (f : KleinCurve → ℝ) (B : SL(2,ℝ)) (z : ℍ) :
    ‖grad (u := u) ref f (cover u B z)‖ = ‖slopeAt (fun w => f (u.p (realFrac B.val w))) z‖ := by
  have fib : cover u B z = cover u B (B⁻¹ • over ref u (cover u B z)) := by
    conv_rhs => unfold cover
    rw [smul_inv_smul]
    exact (over_cover ref _).symm
  obtain ⟨g,hg,e⟩ := cover_fiber u B _ _ fib
  have ev : (fun w => f (u.p (realFrac B.val w))) =ᶠ[𝓝 (z:ℂ)] (f ∘ u.p) ∘ realFrac (B*g).val := by
    filter_upwards [upper_nhds z.im_pos] with w hw
    have k := cover_deck u B hg ⟨w,hw⟩
    unfold cover at k
    rw [←mul_smul,act_frac,act_frac] at k
    exact congrArg f k.symm
  rw [slope_congr ev,slope_frac _ _ z.im_pos,norm_mul,phase_norm _ z.im_pos,mul_one,grad]
  congr 2
  rw [←act_frac,mul_smul,e,smul_inv_smul]

#print axioms grad_lift
#print axioms motion_inner
end
end Klein.Core.Cylinder
