import NDeck

/-! # The area law on every covering of the quartic
The local area formula of the uniformizing map gives the integrated inequality
on each injective regular chart. Images of Borel sets are Borel by the theorem
of Lusin and Souslin, so a countable partition into small pieces suffices. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard Klein.Stability.Symmetry.Canonical
open scoped ComplexConjugate UpperHalfPlane MatrixGroups Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

theorem plane_det (a : ℂ) :
    |(((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ).det| = ‖a‖^2 := by
  let L := ((1 : ℂ →L[ℂ] ℂ).smulRight a).restrictScalars ℝ
  have h (w : ℂ) : (L : ℂ →ₗ[ℝ] ℂ) w = w * a := rfl
  change |L.det| = ‖a‖^2
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,h,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,one_mul,
    Complex.I_mul_re,Complex.I_mul_im]
  rw [show a.re * a.re - -a.im * a.im = ‖a‖^2 by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring,abs_of_nonneg (sq_nonneg _)]

/-- Hyperbolic area in the half-plane. -/
def upperArea (E : Set ℂ) := ∫⁻ w in E, ENNReal.ofReal (1/w.im^2) ∂volume

theorem frac_den (B : SL(2,ℝ)) {w : ℂ} (h : 0 < w.im) : ((B.val 1 0 : ℝ):ℂ)*w+(B.val 1 1 : ℝ) ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (B : Matrix.GLPos (Fin 2) ℝ) ⟨w,h⟩

theorem frac_deriv (B : SL(2,ℝ)) {w : ℂ} (h : 0 < w.im) :
    HasDerivAt (realFrac B.val) (1/((B.val 1 0 : ℝ)*w+(B.val 1 1 : ℝ))^2) w := by
  have n := frac_den B h
  have d := B.property
  rw [Matrix.det_fin_two] at d
  have dc : (B.val 0 0 : ℂ)*B.val 1 1-B.val 0 1*B.val 1 0 = 1 := by exact_mod_cast d
  have t := hasDerivAt_id' w
  have k := ((t.const_mul (B.val 0 0 : ℂ)).add_const (B.val 0 1 : ℂ)).div
    ((t.const_mul (B.val 1 0 : ℂ)).add_const (B.val 1 1 : ℂ)) n
  convert k using 1
  congr 1
  linear_combination -dc

theorem frac_im (B : SL(2,ℝ)) (w : ℂ) :
    (realFrac B.val w).im = w.im/‖((B.val 1 0 : ℝ):ℂ)*w+(B.val 1 1 : ℝ)‖^2 := by
  have d := B.property
  rw [Matrix.det_fin_two] at d
  rw [realFrac,Complex.div_im,←sub_div,Complex.sq_norm]
  congr 1
  simp
  linear_combination w.im*d

theorem upperArea_frac (B : SL(2,ℝ)) {E : Set ℂ} (hc : MeasurableSet E) (h : ∀ w ∈ E, 0 < w.im) :
    upperArea (realFrac B.val '' E) = upperArea E := by
  have der : ∀ w ∈ E, HasFDerivWithinAt (realFrac B.val)
      (((1 : ℂ →L[ℂ] ℂ).smulRight (1/((B.val 1 0 : ℝ)*w+(B.val 1 1 : ℝ))^2 : ℂ)).restrictScalars ℝ) E w :=
    fun w hw => ((frac_deriv B (h w hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have inj : InjOn (realFrac B.val) E := by
    intro w hw z hz e
    let w' : ℍ := ⟨w,h w hw⟩
    let z' : ℍ := ⟨z,h z hz⟩
    have k : B • w' = B • z' :=
      UpperHalfPlane.ext ((act_frac B w').trans (Eq.trans e (act_frac B z').symm))
    exact congrArg (fun p : ℍ => (p:ℂ)) (smul_left_cancel B k)
  unfold upperArea
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hc der inj]
  refine setLIntegral_congr_fun hc ?_
  filter_upwards with w hw
  have n := norm_pos_iff.mpr (frac_den B (h w hw))
  have p := h w hw
  rw [plane_det,← ENNReal.ofReal_mul (sq_nonneg _),frac_im B w]
  congr 1
  rw [norm_div,norm_one,norm_pow]
  field_simp
  try ring

/-- A chart as a map of the plane. -/
def chartMap (U : ℝ → ℝ → ℍ) (p : ℝ × ℝ) : ℂ := (U p.1 p.2 : ℂ)

section Chart
variable {U : ℝ → ℝ → ℍ}
  (h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (U p.1 p.2).re))
  (h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (U p.1 p.2).im))
include h1 h2

theorem chart_jac (p : ℝ × ℝ) :
    |((fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).re) p).prod (fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).im) p)).det| /
      (U p.1 p.2).im^2 = jac U p.1 p.2 := by
  have line1 (r : ℝ) (s : ℝ) : HasDerivAt (fun t : ℝ => ((t,r) : ℝ × ℝ)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s r)
  have line2 (r : ℝ) (s : ℝ) : HasDerivAt (fun t : ℝ => ((s,t) : ℝ × ℝ)) (0,1) r :=
    (hasDerivAt_const r s).prodMk (hasDerivAt_id' r)
  have d1 := (h1.differentiable le_rfl (p.1,p.2)).hasFDerivAt
  have d2 := (h2.differentiable le_rfl (p.1,p.2)).hasFDerivAt
  have a1 : deriv (fun t => (U t p.2).re) p.1 = fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).re) p (1,0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t,p.2) : ℝ × ℝ)) p.1 d1 (line1 p.2 p.1)).deriv
  have a2 : deriv (fun t => (U t p.2).im) p.1 = fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).im) p (1,0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t,p.2) : ℝ × ℝ)) p.1 d2 (line1 p.2 p.1)).deriv
  have b1 : deriv (fun t => (U p.1 t).re) p.2 = fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).re) p (0,1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((p.1,t) : ℝ × ℝ)) p.2 d1 (line2 p.2 p.1)).deriv
  have b2 : deriv (fun t => (U p.1 t).im) p.2 = fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).im) p (0,1) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((p.1,t) : ℝ × ℝ)) p.2 d2 (line2 p.2 p.1)).deriv
  rw [jac,a1,a2,b1,b2,ContinuousLinearMap.det,← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  rw [abs_sub_comm]
  congr 2
  ring

theorem jac_continuous : Continuous (fun p : ℝ × ℝ => jac U p.1 p.2) := by
  have e : (fun p : ℝ × ℝ => jac U p.1 p.2) = fun p =>
    |((fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).re) p).prod (fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).im) p)).det| /
      (U p.1 p.2).im^2 := funext fun p => (chart_jac h1 h2 p).symm
  rw [e]
  have c := (h1.continuous_fderiv le_rfl).prodMk (h2.continuous_fderiv le_rfl)
  have d : Continuous fun p => ((fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).re) p).prod
      (fderiv ℝ (fun q : ℝ × ℝ => (U q.1 q.2).im) p)) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp c
  exact (ContinuousLinearMap.continuous_det.comp d).abs.div (h2.continuous.pow 2)
    fun p => pow_ne_zero _ (U p.1 p.2).im_pos.ne'

theorem chart_continuous : Continuous (chartMap U) := by
  have e : chartMap U = fun p => ((U p.1 p.2).re : ℂ)+((U p.1 p.2).im : ℂ)*Complex.I :=
    funext fun p => (Complex.re_add_im _).symm
  rw [e]
  exact (Complex.continuous_ofReal.comp h1.continuous).add
    ((Complex.continuous_ofReal.comp h2.continuous).mul continuous_const)

/-- The change of variables of an injective chart. -/
theorem chart_area {T : Set (ℝ × ℝ)} (hT : MeasurableSet T) (inj : InjOn (chartMap U) T) :
    upperArea (chartMap U '' T) = ∫⁻ p in T, ENNReal.ofReal (jac U p.1 p.2) := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => ((U p.1 p.2).re,(U p.1 p.2).im)
  have im : chartMap U '' T = Complex.measurableEquivRealProd ⁻¹' (ψ '' T) := by
    ext w; constructor
    · rintro ⟨p,hp,rfl⟩; exact ⟨p,hp,rfl⟩
    · rintro ⟨p,hp,e⟩
      exact ⟨p,hp,Complex.measurableEquivRealProd.injective e⟩
  have iψ : InjOn ψ T := fun p hp q hq e => inj hp hq (Complex.measurableEquivRealProd.injective e)
  unfold upperArea
  rw [im]
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun q => ENNReal.ofReal (1/q.2^2)) _).trans ?_
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT
    (fun p _ => ((h1.differentiable le_rfl p).hasFDerivAt.prodMk
      (h2.differentiable le_rfl p).hasFDerivAt).hasFDerivWithinAt) iψ]
  refine setLIntegral_congr_fun hT ?_
  filter_upwards with p _
  rw [← ENNReal.ofReal_mul (abs_nonneg _),←chart_jac h1 h2]
  congr 1
  change _*(1/(U p.1 p.2).im^2) = _
  ring
end Chart

variable (u : UpperUniformization)

theorem upper_continuous : ContinuousOn u.p {w | 0 < w.im} := by
  obtain ⟨H,h⟩ := u.disk
  have cd (w : {w : ℂ // 0 < w.im}) : ‖(w.val-Complex.I)/(w.val+Complex.I)‖ < 1 := by
    obtain ⟨z,hz,e⟩ := KSV.onto w.2
    have n := upper_den_ne hz
    have : (w.val-Complex.I)/(w.val+Complex.I) = z := by
      have a : w.val+Complex.I ≠ 0 := by
        intro a
        have b := congrArg Complex.im a
        have c := w.2
        simp at b; linarith
      rw [div_eq_iff a,←e,upperPoint]
      field_simp
      ring
    rwa [this]
  have back (w : {w : ℂ // 0 < w.im}) : upperPoint ((w.val-Complex.I)/(w.val+Complex.I)) = w.val := by
    have a : w.val+Complex.I ≠ 0 := by
      intro a
      have b := congrArg Complex.im a
      have c := w.2
      simp at b; linarith
    rw [upperPoint,div_eq_iff (upper_den_ne (cd w))]
    field_simp
    ring
  have cw : Continuous fun w : {w : ℂ // 0 < w.im} => (⟨_,cd w⟩ : UnitDisk) := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.sub continuous_const).div (continuous_subtype_val.add continuous_const) ?_
    intro w a
    have b := congrArg Complex.im a
    have c := w.2
    simp at b; linarith
  rw [continuousOn_iff_continuous_restrict]
  have e : ({w : ℂ | 0 < w.im}).restrict u.p = fun w => H (Quotient.mk orbits (⟨_,cd w⟩ : UnitDisk)) := by
    funext w
    rw [h]
    exact congrArg u.p (back w).symm
  rw [e]
  exact H.continuous.comp (continuous_quotient_mk'.comp cw)

/-- The area law on each covering. -/
theorem cover_area (B : SL(2,ℝ)) : AreaLaw (cover u B) u.area := by
  intro U h1 h2 pos a b c d hab hcd inj f hf fpos
  let S : Set (ℝ × ℝ) := Ico a b ×ˢ Icc c d
  let Φ : ℝ × ℝ → KleinCurve := fun p => cover u B (U p.1 p.2)
  let ν : Measure (ℝ × ℝ) := volume.withDensity fun p => ENNReal.ofReal (jac U p.1 p.2)
  have mS : MeasurableSet S := measurableSet_Ico.prod measurableSet_Icc
  let W : ℝ × ℝ → ℂ := fun p => realFrac B.val (chartMap U p)
  have hW (p) : W p = ((B • U p.1 p.2 : ℍ) : ℂ) := (act_frac B _).symm
  have posW (p) : 0 < (W p).im := by rw [hW]; exact (B • U p.1 p.2).im_pos
  have cW : Continuous W := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have k : ContinuousAt (realFrac B.val) (chartMap U p) := (frac_deriv B (U p.1 p.2).im_pos).continuousAt
    exact ContinuousAt.comp k (chart_continuous h1 h2).continuousAt
  have eΦ : Φ = u.p ∘ W := funext fun p => by simp only [Φ,cover,Function.comp,hW]
  have cΦ : Continuous Φ := by
    rw [eΦ]; exact (upper_continuous u).comp_continuous cW posW
  have mj : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (jac U p.1 p.2) :=
    (jac_continuous h1 h2).measurable.ennreal_ofReal
  have ichart : InjOn (chartMap U) S := fun p hp q hq e => inj hp hq
    (congrArg (cover u B) (UpperHalfPlane.ext e))
  -- small compact pieces
  have small (T : Set (ℝ × ℝ)) (k : IsCompact T) (s : T ⊆ S) (V : Set ℂ) (hV : W '' T ⊆ V)
      (l : ∀ E : Set ℂ, IsCompact E → E ⊆ V → u.area (u.p '' E) = ∫⁻ w in E, ENNReal.ofReal (1/w.im^2)) :
      ν T = u.area (Φ '' T) := by
    rw [eΦ,image_comp,l _ (k.image cW) hV]
    change _ = upperArea _
    have e : W '' T = realFrac B.val '' (chartMap U '' T) := by rw [←image_comp]; rfl
    rw [e,upperArea_frac B (k.image (chart_continuous h1 h2)).measurableSet
      (by rintro _ ⟨p,_,rfl⟩; exact (U p.1 p.2).im_pos),
      chart_area h1 h2 k.measurableSet (ichart.mono s),withDensity_apply _ k.measurableSet]
  choose! V oV mV _ lV using u.local_area
  have oN (p : ℝ × ℝ) : W ⁻¹' V (W p) ∈ 𝓝 p := cW.continuousAt.preimage_mem_nhds ((oV _ (posW p)).mem_nhds (mV _ (posW p)))
  obtain ⟨C,cC,hC⟩ := TopologicalSpace.countable_cover_nhds oN
  have imgM {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (s : A ⊆ S) : MeasurableSet (Φ '' A) :=
    hA.image_of_continuousOn_injOn cΦ.continuousOn (inj.mono s)
  have fin : IsLocallyFiniteMeasure ν :=
    IsLocallyFiniteMeasure.withDensity_ofReal (jac_continuous h1 h2)
  have piece (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (s : A ⊆ S) (p : ℝ × ℝ) (hp : A ⊆ W ⁻¹' V (W p)) :
      ν A ≤ u.area (Φ '' A) := by
    rw [hA.measure_eq_iSup_isCompact]
    refine iSup₂_le fun T hT => iSup_le fun k => ?_
    rw [small T k (hT.trans s) (V (W p)) (image_subset_iff.mpr (hT.trans hp)) (lV _ (posW p))]
    exact measure_mono (image_mono hT)
  have whole (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) (s : A ⊆ S) : ν A ≤ u.area (Φ '' A) := by
    have ne : C.Nonempty := by
      have m : ((0:ℝ),(0:ℝ)) ∈ ⋃ x ∈ C, W ⁻¹' V (W x) := hC ▸ mem_univ _
      obtain ⟨x,hx⟩ := mem_iUnion.mp m
      obtain ⟨hx,_⟩ := mem_iUnion.mp hx
      exact ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := cC.exists_eq_range ne
    let N : ℕ → Set (ℝ × ℝ) := fun n => W ⁻¹' V (W (x n))
    have oNn (n) : MeasurableSet (N n) := ((oV _ (posW _)).preimage cW).measurableSet
    let D := fun n => A ∩ disjointed N n
    have mD (n) : MeasurableSet (D n) := hA.inter (MeasurableSet.disjointed oNn n)
    have dD : Pairwise (Function.onFun Disjoint D) := fun i j ij =>
      ((disjoint_disjointed N) ij).mono inter_subset_right inter_subset_right
    have uD : A = ⋃ n, D n := by
      rw [←inter_iUnion,iUnion_disjointed]
      have : ⋃ n, N n = univ := by rw [←hC,biUnion_range]
      rw [this,inter_univ]
    have sD (n) : D n ⊆ S := inter_subset_left.trans s
    calc ν A = ∑' n, ν (D n) := by conv_lhs => rw [uD]
                                   exact measure_iUnion dD mD
      _ ≤ ∑' n, u.area (Φ '' D n) := ENNReal.tsum_le_tsum fun n =>
        piece _ (mD n) (sD n) (x n) (inter_subset_right.trans (disjointed_subset N n))
      _ = u.area (⋃ n, Φ '' D n) := by
        refine (measure_iUnion ?_ fun n => imgM (mD n) (sD n)).symm
        intro i j ij
        rw [Function.onFun,disjoint_left]
        rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
        have := inj (sD j hq) (sD i hp) e
        subst this
        exact disjoint_left.mp (dD ij) hp hq
      _ = u.area (Φ '' A) := by rw [←image_iUnion,←uD]
  have le : (ν.restrict S).map Φ ≤ u.area := by
    refine Measure.le_iff.mpr fun E hE => ?_
    rw [Measure.map_apply cΦ.measurable hE,Measure.restrict_apply (cΦ.measurable hE)]
    exact (whole _ ((cΦ.measurable hE).inter mS) inter_subset_right).trans
      (measure_mono (by rintro _ ⟨p,hp,rfl⟩; exact hp.1))
  have i1 : Integrable f ((ν.restrict S).map Φ) := hf.mono_measure le
  have i2 : Integrable (f ∘ Φ) (ν.restrict S) := (integrable_map_measure i1.aestronglyMeasurable cΦ.aemeasurable).mp i1
  have rS : ν.restrict S = (volume.restrict (Icc a b ×ˢ Icc c d)).withDensity fun p => ENNReal.ofReal (jac U p.1 p.2) := by
    have ae : (S : Set (ℝ × ℝ)) =ᵐ[volume] (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)) :=
      Measure.set_prod_ae_eq Ico_ae_eq_Icc (ae_eq_refl _)
    rw [restrict_withDensity mS,Measure.restrict_congr_set ae]
  rw [rS] at i2
  have top : ∀ᵐ p ∂(volume.restrict (Icc a b ×ˢ Icc c d) : Measure (ℝ × ℝ)), ENNReal.ofReal (jac U p.1 p.2) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have i3 := (integrable_withDensity_iff_integrable_smul' mj top).mp i2
  have eq (p : ℝ × ℝ) : (ENNReal.ofReal (jac U p.1 p.2)).toReal • (f ∘ Φ) p = jac U p.1 p.2*f (cover u B (U p.1 p.2)) := by
    rw [ENNReal.toReal_ofReal (pos _ _).le]; rfl
  simp only [eq] at i3
  have vol : (volume.restrict (Icc a b ×ˢ Icc c d) : Measure (ℝ × ℝ)) =
      (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)) := by
    rw [Measure.prod_restrict]; rfl
  have total : ∫ p, jac U p.1 p.2*f (cover u B (U p.1 p.2)) ∂volume.restrict (Icc a b ×ˢ Icc c d) ≤ ∫ p, f p ∂u.area := by
    have q := integral_withDensity_eq_integral_toReal_smul mj top (f ∘ Φ)
    simp only [eq] at q
    rw [←q,←rS]
    change ∫ p, f (Φ p) ∂ν.restrict S ≤ _
    rw [←integral_map cΦ.aemeasurable i1.aestronglyMeasurable]
    exact integral_mono_measure le (Filter.Eventually.of_forall fpos) hf
  rw [vol] at i3 total
  have row := i3.integral_prod_right
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le]
    exact row
  · rw [intervalIntegral.integral_of_le hcd.le,←integral_Icc_eq_integral_Ioc]
    rw [integral_prod_symm _ i3] at total
    exact total

#print axioms cover_area
end
end Klein.Core.Cylinder
