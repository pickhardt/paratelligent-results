import NGrad

/-! # The class of Lipschitz functions
It contains the constants, is closed under truncation and differences, and its gradients are
bounded. The potential of the 21 curves is the only Lipschitz solution of its weak equation,
so it is invariant under the 336 symmetries. -/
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

/-- A function on the quartic with continuous lift is continuous. -/
theorem descend_continuous {f : KleinCurve → ℝ} (h : Continuous fun z : ℍ => f (coverMap u z)) : Continuous f := by
  obtain ⟨H,k⟩ := u.disk
  have c : Continuous fun z : UnitDisk => lifted z.2 := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous fun z : UnitDisk => upperPoint z.val
    unfold upperPoint
    exact (by fun_prop : Continuous fun z : UnitDisk => _).div (by fun_prop) fun z => upper_den_ne z.2
  have q : Continuous (f ∘ H) := by
    refine continuous_coinduced_dom.mpr ?_
    have e : (f ∘ H) ∘ (Quotient.mk orbits) = fun z : UnitDisk => f (coverMap u (lifted z.2)) :=
      funext fun z => congrArg f (k z)
    change Continuous ((f ∘ H) ∘ (Quotient.mk orbits))
    rw [e]; exact h.comp c
  have e : f = (f ∘ H) ∘ H.symm := by funext p; simp
  rw [e]; exact q.comp H.symm.continuous

namespace Lip
variable {f g : KleinCurve → ℝ}

theorem continuous (h : Lip u f) : Continuous f := descend_continuous (Exists.choose_spec h).continuous

theorem const (c : ℝ) : Lip u fun _ => c := ⟨0,LipschitzWith.const c⟩

theorem sub (h : Lip u f) (k : Lip u g) : Lip u fun p => f p-g p := by
  obtain ⟨K,h⟩ := h; obtain ⟨J,k⟩ := k
  exact ⟨K+J,h.sub k⟩

theorem below (h : Lip u f) (c : ℝ) : Lip u fun p => max (c-f p) 0 := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,LipschitzWith.max_const ?_ 0⟩
  simpa using (LipschitzWith.const (α := ℍ) c).sub h

theorem above (h : Lip u f) (c : ℝ) : Lip u fun p => max (f p-c) 0 := by
  obtain ⟨K,h⟩ := h
  refine ⟨K,LipschitzWith.max_const ?_ 0⟩
  simpa using h.sub (LipschitzWith.const (α := ℍ) c)

theorem mirror_isometry : Isometry mirror := Isometry.of_dist_eq fun z w => by
  rw [UpperHalfPlane.dist_eq,UpperHalfPlane.dist_eq]
  have e : dist (mirror z : ℂ) (mirror w) = dist (z:ℂ) w := by
    rw [mirror_coe,mirror_coe,dist_neg_neg,Complex.dist_conj_conj]
  have i (z : ℍ) : (mirror z).im = z.im := by
    change (-conj (z:ℂ)).im = _; simp
  rw [e,i,i]

theorem flip_isometry (b : Bool) : Isometry (flipBy b) := by
  cases b
  · exact mirror_isometry
  · exact isometry_id

theorem lift {T : KleinCurve → KleinCurve} {M : SL(2,ℝ)} {b : Bool}
    (h : ∀ z : ℍ, T (u.p z) = u.p (M • flipBy b z : ℍ)) (k : Lip u f) : Lip u (f ∘ T) := by
  obtain ⟨K,k⟩ := k
  refine ⟨K,?_⟩
  have e : (fun z : ℍ => (f ∘ T) (coverMap u z)) = (fun z : ℍ => f (coverMap u z)) ∘ fun z => M • flipBy b z :=
    funext fun z => congrArg f (h z)
  rw [e]
  have i : Isometry fun z : ℍ => M • flipBy b z := (isometry_smul ℍ M).comp (flip_isometry b)
  simpa using k.comp i.lipschitz

theorem motion (h : Lip u f) (k : Symmetry.G) : Lip u (f ∘ motion u.data.edge k) := by
  obtain ⟨M,b,l⟩ := motion_lift (u := u) k
  exact h.lift l

end Lip

/-- The gradient of a Lipschitz function is bounded by its Lipschitz constant. -/
theorem slope_bound {f : KleinCurve → ℝ} {K : ℝ≥0} (h : LipschitzWith K fun z : ℍ => f (coverMap u z)) (z : ℍ) :
    ‖slopeAt (f ∘ u.p) z‖ ≤ K := by
  by_cases d : DifferentiableAt ℝ (f ∘ u.p) (z:ℂ)
  swap
  · rw [slopeAt,fderiv_zero_of_not_differentiableAt d]; simp
  set a := slopeAt (f ∘ u.p) z
  have y := z.im_pos
  have key (C : ℝ≥0) (hC : (K:ℝ)/z.im < C) : ‖a‖ ≤ C*z.im := by
    have near : ∃ t ∈ 𝓝 (z:ℂ), LipschitzOnWith C (f ∘ u.p) t := by
      have c : ContinuousAt (fun p : ℂ × ℂ => (K:ℝ)/√(p.1.im*p.2.im)) ((z:ℂ),(z:ℂ)) := by
        refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
        exact (Real.sqrt_pos.mpr (mul_pos y y)).ne'
      have v : (K:ℝ)/√((z:ℂ).im*(z:ℂ).im) = K/z.im := by
        change (K:ℝ)/√(z.im*z.im) = _
        rw [Real.sqrt_mul_self y.le]
      have ev := c.eventually_lt continuousAt_const (show (K:ℝ)/√((z:ℂ).im*(z:ℂ).im) < C by rw [v]; exact hC)
      rw [nhds_prod_eq] at ev
      obtain ⟨t,ht,ev⟩ := eventually_prod_self_iff (r := fun a b : ℂ => (K:ℝ)/√(a.im*b.im) < C).mp ev
      refine ⟨t ∩ {w | 0 < w.im},inter_mem ht (upper_nhds y),LipschitzOnWith.of_dist_le_mul fun w hw v hv => ?_⟩
      have b := h.dist_le_mul ⟨w,hw.2⟩ ⟨v,hv.2⟩
      have m := UpperHalfPlane.dist_le_dist_coe_div_sqrt ⟨w,hw.2⟩ ⟨v,hv.2⟩
      have e := ev w hw.1 v hv.1
      change dist (f (u.p w)) (f (u.p v)) ≤ _ at b
      change dist (f (u.p w)) (f (u.p v)) ≤ _
      calc _ ≤ (K:ℝ)*(dist w v/√(w.im*v.im)) := b.trans (mul_le_mul_of_nonneg_left m K.coe_nonneg)
        _ = (K:ℝ)/√(w.im*v.im)*dist w v := by ring
        _ ≤ C*dist w v := mul_le_mul_of_nonneg_right e.le dist_nonneg
    obtain ⟨t,ht,lt⟩ := near
    have n := d.hasFDerivAt.le_of_lipschitzOn ht lt
    have s := slope_apply (f ∘ u.p) y (conj a)
    have v : (a*conj a).re = ‖a‖^2 := by
      rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    change _ = (a*conj a).re/z.im at s
    rw [v] at s
    have w := (fderiv ℝ (f ∘ u.p) (z:ℂ)).le_of_opNorm_le n (conj a)
    rw [s,Complex.norm_conj,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ y] at w
    rcases (norm_nonneg a).eq_or_lt with e|p
    · rw [←e]; positivity
    · have : ‖a‖*‖a‖ ≤ (C*z.im)*‖a‖ := by nlinarith only [w]
      exact le_of_mul_le_mul_right this p
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have p : 0 ≤ ((K:ℝ)+ε)/z.im := by positivity
  have := key ⟨_,p⟩ (by change (K:ℝ)/z.im < ((K:ℝ)+ε)/z.im; exact div_lt_div_of_pos_right (by linarith) y)
  change ‖a‖ ≤ ((K:ℝ)+ε)/z.im*z.im at this
  rwa [div_mul_cancel₀ _ y.ne'] at this

theorem Lip.bounded {f : KleinCurve → ℝ} (h : Lip u f) : ∃ C, ∀ p, ‖grad (u := u) ref f p‖ ≤ C := by
  obtain ⟨K,h⟩ := h
  exact ⟨K,fun p => slope_bound h _⟩

theorem grad_const (c : ℝ) (p : KleinCurve) : grad (u := u) ref (fun _ => c) p = 0 := by
  have : (fun _ => c) ∘ u.p = fun _ : ℂ => c := rfl
  rw [grad,this,slopeAt]; simp

theorem lift_continuousAt {f : KleinCurve → ℝ} (h : Lip u f) (z : ℍ) : ContinuousAt (f ∘ u.p) (z:ℂ) :=
  ContinuousAt.comp h.continuous.continuousAt ((upper_continuous u).continuousAt (upper_nhds z.im_pos))

theorem slope_min {F : ℂ → ℝ} {z : ℂ} (h : IsLocalMin F z) : slopeAt F z = 0 := by
  rw [slopeAt,h.fderiv_eq_zero]; simp

/-- The gradient of a truncation, at every point. -/
theorem grad_below {f : KleinCurve → ℝ} (h : Lip u f) (c : ℝ) (p : KleinCurve) :
    grad (u := u) ref (fun q => max (c-f q) 0) p = if f p < c then -grad (u := u) ref f p else 0 := by
  have v : (f ∘ u.p) (over ref u p) = f p := congrArg f (over_cover ref p)
  have ct := lift_continuousAt h (over ref u p)
  split
  · rename_i a
    have ev : (fun q => max (c-f q) 0) ∘ u.p =ᶠ[𝓝 ((over ref u p : ℍ):ℂ)] fun w => c-(f ∘ u.p) w := by
      filter_upwards [ct.eventually_lt continuousAt_const (by rwa [v])] with w hw
      exact max_eq_left (sub_nonneg.mpr hw.le)
    rw [grad,slope_congr ev,grad,slopeAt,slopeAt,fderiv_const_sub]
    simp; ring
  · rename_i a
    rcases (not_lt.mp a).eq_or_lt with e|e
    · refine slope_min (Eventually.of_forall fun w => ?_)
      change max (c-(f ∘ u.p) (over ref u p)) 0 ≤ max (c-(f ∘ u.p) w) 0
      rw [v,←e,sub_self,max_self]; exact le_max_right _ _
    · have ev : (fun q => max (c-f q) 0) ∘ u.p =ᶠ[𝓝 ((over ref u p : ℍ):ℂ)] fun _ => 0 := by
        filter_upwards [continuousAt_const.eventually_lt ct (by rwa [v])] with w hw
        exact max_eq_right (sub_nonpos.mpr hw.le)
      rw [grad,slope_congr ev,slopeAt]; simp

theorem grad_neg (f : KleinCurve → ℝ) (p : KleinCurve) :
    grad (u := u) ref (fun q => -f q) p = -grad (u := u) ref f p := by
  have e : (fun q => -f q) ∘ u.p = fun w => -(f ∘ u.p) w := rfl
  rw [grad,e,grad,slopeAt,slopeAt,fderiv_neg]; simp; ring

theorem Lip.neg {f : KleinCurve → ℝ} (h : Lip u f) : Lip u fun p => -f p := by
  simpa using (Lip.const 0).sub h

theorem grad_above {f : KleinCurve → ℝ} (h : Lip u f) (c : ℝ) (p : KleinCurve) :
    grad (u := u) ref (fun q => max (f q-c) 0) p = if c < f p then grad (u := u) ref f p else 0 := by
  have k := grad_below ref h.neg (-c) p
  have e : (fun q => max (-c- -f q) 0) = fun q => max (f q-c) 0 := by funext q; congr 1; ring
  rw [e,grad_neg,neg_neg] at k
  rw [k]; simp only [neg_lt_neg_iff]

/-- The lifts chosen for the points of the quartic avoid a null set almost surely. -/
theorem over_null {N : Set ℂ} (h : volume N = 0) : ∀ᵐ p ∂u.area, ((over ref u p : ℍ):ℂ) ∉ N := by
  haveI : IsFiniteMeasure u.area := EdgeModel.finite u.data.edge
  haveI : CompactSpace KleinCurve := surface_compact
  set A := toMeasurable volume N
  have mA : MeasurableSet A := measurableSet_toMeasurable _ _
  have nA : volume A = 0 := by rw [measure_toMeasurable,h]
  have piece (z : ℍ) : ∃ K ∈ 𝓝 (z:ℂ), u.area (u.p '' (A ∩ K)) = 0 := by
    obtain ⟨V,oV,zV,sV,law⟩ := u.local_area z z.im_pos
    obtain ⟨U,hU,iU⟩ := coverMap_injective u ref z
    have n : V ∩ ((↑) '' U : Set ℂ) ∈ 𝓝 (z:ℂ) :=
      inter_mem (oV.mem_nhds zV) (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU)
    obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
    let K := Metric.closedBall (z:ℂ) r
    have inj : InjOn u.p K := by
      intro x hx y hy e
      obtain ⟨a,ha,rfl⟩ := (hB hx).2
      obtain ⟨b,hb,rfl⟩ := (hB hy).2
      exact congrArg _ (iU ha hb e)
    have cK : ContinuousOn u.p K := (upper_continuous u).mono fun x hx => sV (hB hx).1
    refine ⟨K,Metric.closedBall_mem_nhds _ hr,?_⟩
    have mE : MeasurableSet (u.p '' (A ∩ K)) :=
      (mA.inter Metric.isClosed_closedBall.measurableSet).image_of_continuousOn_injOn
        (cK.mono inter_subset_right) (inj.mono inter_subset_right)
    rw [mE.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
    refine le_antisymm (iSup₂_le fun T hT => iSup_le fun kT => ?_) bot_le
    let E := K ∩ u.p ⁻¹' T
    have kE : IsCompact E := by
      obtain ⟨F,cF,eF⟩ := continuousOn_iff_isClosed.mp cK T kT.isClosed
      have : E = F ∩ K := by rw [←eF,inter_comm]
      rw [this]; exact (isCompact_closedBall _ _).inter_left cF
    have im : u.p '' E = T := by
      ext p; constructor
      · rintro ⟨x,hx,rfl⟩; exact hx.2
      · intro hp
        obtain ⟨x,hx,rfl⟩ := hT hp
        exact ⟨x,⟨hx.2,hp⟩,rfl⟩
    have sub : E ⊆ A := by
      intro x hx
      obtain ⟨y,hy,e⟩ := hT hx.2
      exact inj hy.2 hx.1 e ▸ hy.1
    rw [←im,law E kE fun x hx => (hB hx.1).1,Measure.restrict_eq_zero.mpr (measure_mono_null sub nA)]
    simp
  choose K hK z using piece
  obtain ⟨C,cC,hC⟩ := TopologicalSpace.countable_cover_nhds
    fun z : ℍ => UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds (hK z)
  refine measure_mono_null (fun p hp => ?_) ((measure_biUnion_null_iff cC).mpr fun x _ => z x)
  have m : over ref u p ∈ ⋃ x ∈ C, ((↑) ⁻¹' K x : Set ℍ) := hC ▸ mem_univ _
  obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp m
  simp only [mem_compl_iff,mem_setOf_eq,not_not] at hp
  exact mem_iUnion₂.mpr ⟨x,hx,_,⟨subset_toMeasurable _ _ hp,hm⟩,over_cover ref p⟩

/-- Rademacher's theorem in the half-plane. -/
theorem Lip.plane {f : KleinCurve → ℝ} (h : Lip u f) (B : SL(2,ℝ)) :
    volume {w : ℂ | 0 < w.im ∧ ¬ DifferentiableAt ℝ (fun w => f (u.p (realFrac B.val w))) w} = 0 := by
  obtain ⟨K,h⟩ := h
  refine measure_null_of_locally_null _ fun x hx => ?_
  let G : ℂ → ℝ := fun w => f (u.p (realFrac B.val w))
  let δ : ℝ := x.im/2
  have hδ : 0 < δ := half_pos hx.1
  have hs : IsOpen {w : ℂ | δ < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have lp : LipschitzOnWith (K*Real.toNNReal (1/δ)) G {w : ℂ | δ < w.im} :=
    LipschitzOnWith.of_dist_le_mul fun w hw v hv => by
      have pw : 0 < w.im := hδ.trans hw
      have pv : 0 < v.im := hδ.trans hv
      have b := (h.comp (isometry_smul ℍ B).lipschitz).dist_le_mul ⟨w,pw⟩ ⟨v,pv⟩
      let W : ℍ := ⟨w,pw⟩
      let V : ℍ := ⟨v,pv⟩
      have m : dist W V ≤ dist w v/√(w.im*v.im) := UpperHalfPlane.dist_le_dist_coe_div_sqrt ⟨w,pw⟩ ⟨v,pv⟩
      have eq (x : ℂ) (hx : 0 < x.im) : ((fun z : ℍ => f (coverMap u z)) ∘ fun z : ℍ => B • z) ⟨x,hx⟩ = G x :=
        congrArg (fun y => f (u.p y)) (act_frac B ⟨x,hx⟩)
      rw [eq,eq] at b
      have low : δ ≤ √(w.im*v.im) := Real.le_sqrt_of_sq_le (by
        rw [pow_two]; exact mul_le_mul (le_of_lt hw) (le_of_lt hv) hδ.le pw.le)
      have q : dist w v/√(w.im*v.im) ≤ dist w v/δ := div_le_div_of_nonneg_left dist_nonneg hδ low
      rw [NNReal.coe_mul,Real.coe_toNNReal _ (by positivity)]
      calc _ ≤ _ := b
        _ = (K:ℝ)*dist W V := by simp [W,V]
        _ ≤ (K:ℝ)*(dist w v/δ) := mul_le_mul_of_nonneg_left (m.trans q) K.coe_nonneg
        _ = _ := by ring
  refine ⟨_,inter_mem (mem_nhdsWithin_of_mem_nhds (hs.mem_nhds (half_lt_self hx.1))) self_mem_nhdsWithin,?_⟩
  have r := lp.ae_differentiableWithinAt_of_mem (μ := volume)
  refine measure_mono_null (fun w hw => ?_) (ae_iff.mp r)
  simp only [mem_setOf_eq,Classical.not_imp]
  exact ⟨hw.1,fun d => hw.2.2 (d.differentiableAt (hs.mem_nhds hw.1))⟩

/-- The lift of a Lipschitz function is differentiable at almost every chosen point. -/
theorem Lip.ae {f : KleinCurve → ℝ} (h : Lip u f) : ∀ᵐ p ∂u.area, DifferentiableAt ℝ (f ∘ u.p) (over ref u p) := by
  filter_upwards [over_null ref (h.plane 1)] with p hp
  by_contra n
  refine hp ⟨(over ref u p).im_pos,fun d => n (d.congr_of_eventuallyEq ?_)⟩
  filter_upwards [upper_nhds (over ref u p).im_pos] with w _
  simp [realFrac]

theorem grad_sub {f g : KleinCurve → ℝ} {p : KleinCurve} (hf : DifferentiableAt ℝ (f ∘ u.p) (over ref u p))
    (hg : DifferentiableAt ℝ (g ∘ u.p) (over ref u p)) :
    grad (u := u) ref (fun q => f q-g q) p = grad (u := u) ref f p-grad (u := u) ref g p := by
  have e : (fun q => f q-g q) ∘ u.p = fun w => (f ∘ u.p) w-(g ∘ u.p) w := rfl
  rw [grad,e,grad,grad,slopeAt,slopeAt,slopeAt,fderiv_sub hf hg]
  simp; ring

#print axioms over_null
#print axioms Lip.ae
#print axioms grad_below
#print axioms Lip.bounded
#print axioms Lip.motion
end
end Klein.Core.Cylinder
