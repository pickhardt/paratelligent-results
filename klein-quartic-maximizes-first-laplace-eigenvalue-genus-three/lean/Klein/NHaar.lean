import NMeasure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # Hausdorff measure of the hyperbolic plane
The upper half-plane is a group under `z*w = Im z · w + Re z`, acting on itself by
isometries. Hausdorff measure and hyperbolic area are both left invariant, so
they agree up to a positive finite factor. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter UpperHalfPlane
open scoped ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving
open Spline.Axis (time)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### The group -/
namespace Half

theorem ext' {z w : ℍ} (a : z.re = w.re) (b : z.im = w.im) : z = w := UpperHalfPlane.ext (Complex.ext a b)

def mk' (x y : ℝ) (h : 0 < y) : ℍ := ⟨⟨x,y⟩,h⟩
@[simp] theorem mk_re (x y : ℝ) (h : 0 < y) : (mk' x y h).re = x := rfl
@[simp] theorem mk_im (x y : ℝ) (h : 0 < y) : (mk' x y h).im = y := rfl

@[reducible] def group : Group ℍ where
  mul z w := mk' (z.im*w.re+z.re) (z.im*w.im) (mul_pos z.im_pos w.im_pos)
  one := mk' 0 1 one_pos
  inv z := mk' (-z.re/z.im) (z.im⁻¹) (inv_pos.mpr z.im_pos)
  mul_assoc a b c := by
    apply ext'
    · change (a.im*b.im)*c.re+(a.im*b.re+a.re) = a.im*(b.im*c.re+b.re)+a.re; ring
    · change (a.im*b.im)*c.im = a.im*(b.im*c.im); ring
  one_mul a := by
    apply ext'
    · change 1*a.re+0 = a.re; ring
    · change 1*a.im = a.im; ring
  mul_one a := by
    apply ext'
    · change a.im*0+a.re = a.re; ring
    · change a.im*1 = a.im; ring
  inv_mul_cancel a := by
    have := a.im_pos.ne'
    apply ext'
    · change a.im⁻¹*a.re+-a.re/a.im = 0; field_simp
    · change a.im⁻¹*a.im = 1; field_simp

attribute [local instance] group

theorem mul_re (z w : ℍ) : (z*w).re = z.im*w.re+z.re := rfl
theorem mul_im (z w : ℍ) : (z*w).im = z.im*w.im := rfl

theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, 0 < g x) : Continuous fun x => mk' (f x) (g x) (h x) := by
  refine Continuous.subtype_mk (p := fun z : ℂ => 0 < z.im) (f := fun x => (⟨f x,g x⟩ : ℂ)) ?_ _
  exact Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem re_cont : Continuous fun z : ℍ => z.re := UpperHalfPlane.continuous_re
theorem im_cont : Continuous fun z : ℍ => z.im := UpperHalfPlane.continuous_im

theorem topological : IsTopologicalGroup ℍ where
  continuous_mul := continuous_mk (((im_cont.comp continuous_fst).mul (re_cont.comp continuous_snd)).add (re_cont.comp continuous_fst))
    ((im_cont.comp continuous_fst).mul (im_cont.comp continuous_snd)) _
  continuous_inv := continuous_mk ((re_cont.neg).div im_cont fun z => z.im_pos.ne') (im_cont.inv₀ fun z => z.im_pos.ne') _

theorem dist_of_cosh {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {a b : X} {c d : Y}
    (h : Real.cosh (dist a b) = Real.cosh (dist c d)) : dist a b = dist c d := by
  have := Real.cosh_le_cosh.mp h.le
  have k := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg dist_nonneg,abs_of_nonneg dist_nonneg] at this k
  exact le_antisymm this k

theorem left_isometry (z : ℍ) : Isometry fun w : ℍ => z*w := by
  refine Isometry.of_dist_eq fun a b => dist_of_cosh ?_
  have h := z.im_pos.ne'
  have ha := a.im_pos.ne'
  have hb := b.im_pos.ne'
  rw [cosh_dist',cosh_dist',mul_re,mul_re,mul_im,mul_im]
  field_simp; ring

instance halfBorel : MeasurableSpace ℍ := borel ℍ
instance halfBorelSpace : BorelSpace ℍ := ⟨rfl⟩

/-! ### Hausdorff measure is a Haar measure -/

def flat (z : ℍ) : ℝ × ℝ := (z.re,z.im)
theorem flat_cont : Continuous flat := re_cont.prodMk im_cont
def raise (p : ℝ × ℝ) : ℍ := mk' p.1 (max p.2 1) (lt_max_of_lt_right one_pos)
theorem raise_cont : Continuous raise := continuous_mk continuous_fst (continuous_snd.max continuous_const) _

def box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 1 2
theorem raise_flat {z : ℍ} (h : flat z ∈ box) : raise (flat z) = z := ext' rfl (max_eq_left h.2.1)
theorem flat_raise {p : ℝ × ℝ} (h : p ∈ box) : flat (raise p) = p := Prod.ext rfl (max_eq_left h.2.1)

theorem plane_dist (z w : ℍ) : dist (z:ℂ) w ≤ |z.re-w.re|+|z.im-w.im| := by
  rw [Complex.dist_eq]; exact Complex.norm_le_abs_re_add_abs_im _

theorem flat_dist (z w : ℍ) : dist (flat z) (flat w) ≤ dist (z:ℂ) w := by
  rw [Complex.dist_eq,Prod.dist_eq]
  exact max_le (Complex.abs_re_le_norm ((z:ℂ)-w)) (Complex.abs_im_le_norm ((z:ℂ)-w))

theorem half_le (z w : ℍ) (hz : 1 ≤ z.im) (hw : 1 ≤ w.im) : dist z w ≤ dist (z:ℂ) w := by
  have a : dist z w/2 ≤ Real.sinh (dist z w/2) := Real.self_le_sinh_iff.mpr (by positivity)
  have b : 1 ≤ √(z.im*w.im) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hz hw)
  rw [sinh_half_dist] at a
  have c : dist (z:ℂ) w/(2*√(z.im*w.im)) ≤ dist (z:ℂ) w/2 :=
    div_le_div_of_nonneg_left dist_nonneg two_pos (by linarith)
  linarith

theorem raise_lipschitz : LipschitzWith 2 raise := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  refine (half_le _ _ (le_max_right _ _) (le_max_right _ _)).trans ((plane_dist _ _).trans ?_)
  have a : |(raise p).re-(raise q).re| ≤ dist p q := le_max_left _ _
  have b : |(raise p).im-(raise q).im| ≤ dist p q :=
    (abs_max_sub_max_le_abs _ _ _).trans (le_max_right _ _)
  rw [NNReal.coe_ofNat]; linarith

theorem sinh_small {t : ℝ} (h : 0 ≤ t) (k : t ≤ 1) : Real.sinh t ≤ 2*t := by
  have a := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg h]))
  have b := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg,abs_of_nonneg h]))
  rw [Real.sinh_eq]; nlinarith [a.2,b.1]

theorem flat_lipschitz : LipschitzOnWith 4 flat (flat ⁻¹' box) := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => (flat_dist z w).trans ?_
  obtain ⟨⟨z1,z2⟩,z3,z4⟩ := hz
  obtain ⟨⟨w1,w2⟩,w3,w4⟩ := hw
  change 0 ≤ z.re at z1; change z.re ≤ 1 at z2; change 1 ≤ z.im at z3; change z.im ≤ 2 at z4
  change 0 ≤ w.re at w1; change w.re ≤ 1 at w2; change 1 ≤ w.im at w3; change w.im ≤ 2 at w4
  have d := (half_le z w z3 w3).trans (plane_dist z w)
  have r : |z.re-w.re| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have i : |z.im-w.im| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have s := sinh_small (t := dist z w/2) (by positivity) (by linarith)
  have q : √(z.im*w.im) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have q0 : 0 < √(z.im*w.im) := Real.sqrt_pos.mpr (mul_pos z.im_pos w.im_pos)
  rw [sinh_half_dist,div_le_iff₀ (by positivity)] at s
  have dn : 0 ≤ dist z w := dist_nonneg
  rw [NNReal.coe_ofNat]; nlinarith

theorem image_box : flat '' (flat ⁻¹' box) = box :=
  image_preimage_eq_of_subset fun p hp => ⟨raise p,flat_raise hp⟩

theorem box_volume : (μH[2] : Measure (ℝ × ℝ)) box = 1 := by
  rw [hausdorffMeasure_prod_real,box,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc]
  norm_num

theorem hausdorff_pos : (μH[2] : Measure ℍ) (flat ⁻¹' box) ≠ 0 := by
  intro z
  have := flat_lipschitz.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [image_box,box_volume,z,mul_zero] at this
  exact absurd this (by norm_num)

theorem hausdorff_finite : (μH[2] : Measure ℍ) (flat ⁻¹' box) ≠ ⊤ := by
  have := raise_lipschitz.hausdorffMeasure_image_le (d := 2) (by norm_num) box
  rw [box_volume,mul_one] at this
  have s : flat ⁻¹' box ⊆ raise '' box := fun z hz => ⟨flat z,hz,raise_flat hz⟩
  refine ne_top_of_le_ne_top ?_ ((measure_mono s).trans this)
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top

theorem hausdorff_haar : Measure.IsHaarMeasure (μH[2] : Measure ℍ) := by
  haveI := topological
  haveI : Measure.IsMulLeftInvariant (μH[2] : Measure ℍ) := ⟨fun z => by
    have onto : Function.Surjective fun w : ℍ => z*w := MulAction.surjective z
    rw [(left_isometry z).map_hausdorffMeasure (.inr onto),onto.range_eq,Measure.restrict_univ]⟩
  have c : IsCompact (flat ⁻¹' box) := by
    have e : flat ⁻¹' box = raise '' box := by
      ext z; exact ⟨fun hz => ⟨flat z,hz,raise_flat hz⟩,by rintro ⟨p,hp,rfl⟩; change flat (raise p) ∈ box; rwa [flat_raise hp]⟩
    rw [e]; exact (isCompact_Icc.prod isCompact_Icc).image raise_cont
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior _ _ c ?_ hausdorff_pos hausdorff_finite
  refine ⟨mk' (1/2) (3/2) (by norm_num),mem_interior.mpr ⟨flat ⁻¹' (Ioo 0 1 ×ˢ Ioo 1 2),?_,?_,?_⟩⟩
  · exact preimage_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  · exact (isOpen_Ioo.prod isOpen_Ioo).preimage flat_cont
  · constructor <;> constructor <;> norm_num [flat]

/-! ### The hyperboloid -/

/-- The point of the hyperboloid over a point of the half-plane. -/
def up (z : ℍ) : Space := ((z.im+(z.re^2+1)/z.im)/2,(z.im+(z.re^2-1)/z.im)/2,z.re/z.im)

theorem up_upper (z : ℍ) : upper (up z) := by
  have h := z.im_pos
  refine ⟨?_,?_⟩
  · simp only [lor,Lifted.dot,up]; field_simp; ring
  · change 0 < (z.im+(z.re^2+1)/z.im)/2; positivity

theorem lor_up (z w : ℍ) : lor (up z) (up w) = Real.cosh (dist z w) := by
  have h := z.im_pos.ne'
  have k := w.im_pos.ne'
  rw [cosh_dist']; simp only [lor,Lifted.dot,up]; field_simp; ring

theorem low_pos {p : Space} (h : upper p) : 0 < p.1-p.2.1 := by
  have a := h.1
  have b := h.2
  simp only [lor,Lifted.dot] at a
  nlinarith [sq_nonneg p.2.2,sq_nonneg p.2.1]

def sky : ℍ ≃ₜ Sky where
  toFun z := ⟨up z,up_upper z⟩
  invFun p := mk' (p.val.2.2/(p.val.1-p.val.2.1)) (p.val.1-p.val.2.1)⁻¹ (inv_pos.mpr (low_pos p.property))
  left_inv z := by
    have h := z.im_pos.ne'
    have e : (up z).1-(up z).2.1 = z.im⁻¹ := by simp only [up]; field_simp; ring
    apply ext'
    · change (up z).2.2/((up z).1-(up z).2.1) = z.re
      rw [e]; simp only [up]; field_simp
    · change ((up z).1-(up z).2.1)⁻¹ = z.im
      rw [e,inv_inv]
  right_inv p := by
    have h := (low_pos p.property).ne'
    have e := p.property.1
    simp only [lor,Lifted.dot] at e
    apply Subtype.ext
    obtain ⟨⟨a,b,c⟩,hp⟩ := p
    simp only at h e
    ext <;> simp only [up,mk_re,mk_im] <;> field_simp
    · linear_combination -(a-b)^2*e
    · linear_combination -(a-b)^2*e
  continuous_toFun := by
    have h (z : ℍ) := z.im_pos.ne'
    refine Continuous.subtype_mk ?_ _
    unfold up
    exact ((im_cont.add (((re_cont.pow 2).add continuous_const).div im_cont h)).div_const 2).prodMk
      (((im_cont.add (((re_cont.pow 2).sub continuous_const).div im_cont h)).div_const 2).prodMk (re_cont.div im_cont h))
  continuous_invFun := by
    have c : Continuous fun p : Sky => p.val.1-p.val.2.1 := by fun_prop
    have h (p : Sky) := (low_pos p.property).ne'
    exact continuous_mk ((by fun_prop : Continuous fun p : Sky => p.val.2.2).div c h) (c.inv₀ h) _

/-- Left multiplication as a Lorentz transformation. -/
def liftFun (z : ℍ) (p : Space) : Space :=
  let P := z.im*(p.1+p.2.1)+2*z.re*p.2.2+z.re^2/z.im*(p.1-p.2.1)
  let M := (p.1-p.2.1)/z.im
  ((P+M)/2,(P-M)/2,p.2.2+z.re/z.im*(p.1-p.2.1))

theorem lift_up (z w : ℍ) : liftFun z (up w) = up (z*w) := by
  have h := z.im_pos.ne'
  have k := w.im_pos.ne'
  ext <;> simp only [liftFun,up,mul_re,mul_im] <;> field_simp <;> ring

theorem lift_inv (z : ℍ) (p : Space) : liftFun z⁻¹ (liftFun z p) = p := by
  have h := z.im_pos.ne'
  have a : z⁻¹.re = -z.re/z.im := rfl
  have b : z⁻¹.im = z.im⁻¹ := rfl
  ext <;> simp only [liftFun,a,b] <;> field_simp <;> ring

def liftLin (z : ℍ) : Lin := LinearEquiv.toContinuousLinearEquiv
  { toFun := liftFun z
    map_add' := fun u v => by ext <;> simp only [liftFun,Prod.fst_add,Prod.snd_add] <;> ring
    map_smul' := fun r v => by ext <;> simp only [liftFun,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring
    invFun := liftFun z⁻¹
    left_inv := lift_inv z
    right_inv := fun p => by simpa only [inv_inv] using lift_inv z⁻¹ p }

theorem lift_lorentz (z : ℍ) : Lorentz (liftLin z) where
  time p := by
    have k (w : ℍ) (q : Space) (hq : upper q) : upper (liftFun w q) := by
      have e : up (sky.symm ⟨q,hq⟩) = q := congrArg Subtype.val (sky.apply_symm_apply ⟨q,hq⟩)
      rw [←e,lift_up]; exact up_upper _
    exact ⟨fun h => by simpa only [lift_inv] using k z⁻¹ _ (show upper (liftFun z p) from h),k z p⟩
  inner p q := by
    have h := z.im_pos.ne'
    change lor (liftFun z p) (liftFun z q) = _
    simp only [lor,Lifted.dot,liftFun]; field_simp; ring
  volume p q r := by
    have h := z.im_pos.ne'
    change Darts.Project.det3 (liftFun z p) (liftFun z q) (liftFun z r) = _
    simp only [Darts.Project.det3,Lifted.det,liftFun]; field_simp; ring

/-! ### Area is a Haar measure -/
variable {S : SurfaceGroup} {l : ℕ → ℝ}

/-- The plane of the surface as the half-plane. -/
def half (S : SurfaceGroup) : V ≃ₜ ℍ := S.plane.trans sky.symm

theorem half_cosh (p q : V) : Real.cosh (dist (half S p) (half S q)) = lor (S.plane p).val (S.plane q).val := by
  rw [←lor_up]
  have e (p : V) : up (half S p) = (S.plane p).val := congrArg Subtype.val (sky.apply_symm_apply (S.plane p))
  rw [e,e]

def moved (S : SurfaceGroup) (z : ℍ) : Motion :=
  motionOf (((S.F_lorentz (Homology.origin S)).trans (lift_lorentz z)).trans (S.F_lorentz (Homology.origin S)).symm)

theorem half_shift (G : Loops S l) (z : ℍ) (p : V) : half S (Riemann.shift G.chart (moved S z) p) = z*half S p := by
  apply sky.injective
  have a : sky (half S (Riemann.shift G.chart (moved S z) p)) =
      S.plane (S.plane.symm ⟨liftLin z (S.plane p).val,((lift_lorentz z).time _).mpr (S.plane p).property⟩) :=
    sky.apply_symm_apply _
  rw [a,S.plane.apply_symm_apply]
  apply Subtype.ext
  change liftFun z (S.plane p).val = up (z*half S p)
  rw [←lift_up]
  exact congrArg (liftFun z) (congrArg Subtype.val (sky.apply_symm_apply (S.plane p))).symm

theorem density_eq (p : V) : Spline.Deck.density p = √((1+p.1^2+p.2^2)⁻¹) := by
  have d : 1+p.1^2+p.2^2 ≠ 0 := by positivity
  refine congrArg Real.sqrt ?_
  field_simp; ring

theorem area_haar (G : Loops S l) : ∃ c : ℝ≥0, c ≠ 0 ∧
    Measure.map (half S) SurfaceGroup.skyArea = (c:ℝ≥0∞) • (μH[2] : Measure ℍ) := by
  haveI := topological
  haveI := hausdorff_haar
  let ν := Measure.map (half S) SurfaceGroup.skyArea
  haveI : Measure.IsMulLeftInvariant ν := ⟨fun z => by
    ext T hT
    have mz : Measurable fun w : ℍ => z*w := (left_isometry z).continuous.measurable
    have mh := (half S).continuous.measurable
    rw [Measure.map_apply mz hT,Measure.map_apply mh (mz hT),Measure.map_apply mh hT,
      ←G.shift_area (moved S z) (fun q => ?_) (mh hT)]
    · congr 1; ext p
      simp only [mem_preimage,half_shift]
    · refine ⟨(half S).symm (z⁻¹*half S q),(half S).injective ?_⟩
      rw [half_shift,(half S).apply_symm_apply,mul_inv_cancel_left]⟩
  haveI : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    have cK : IsCompact ((half S) ⁻¹' K) := (half S).isCompact_preimage.mpr hK
    rw [Measure.map_apply (half S).continuous.measurable hK.measurableSet,SurfaceGroup.skyArea,
      withDensity_apply _ cK.measurableSet]
    have b (p : V) : Spline.Deck.Patches.weight p ≤ 1 := by
      unfold Spline.Deck.Patches.weight
      refine ENNReal.ofReal_le_one.mpr ?_
      rw [density_eq]
      exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg p.1,sq_nonneg p.2]))
    refine (lintegral_mono b).trans_lt ?_
    rw [lintegral_one,Measure.restrict_apply_univ]; exact cK.measure_lt_top⟩
  refine ⟨Measure.haarScalarFactor ν μH[2],?_,Measure.isMulLeftInvariant_eq_smul ν μH[2]⟩
  intro z
  have e := Measure.isMulLeftInvariant_eq_smul ν μH[2]
  rw [z,zero_smul] at e
  have u := congrArg (fun m : Measure ℍ => m univ) e
  change ν univ = 0 at u
  rw [Measure.map_apply (half S).continuous.measurable MeasurableSet.univ,preimage_univ,SurfaceGroup.skyArea,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_eq_zero_iff Spline.Deck.Patches.measurable_weight] at u
  have n : ∀ᵐ p ∂(volume : Measure V), False := by
    filter_upwards [u] with p hp
    unfold Spline.Deck.Patches.weight at hp
    refine absurd (ENNReal.ofReal_eq_zero.mp hp) (not_le.mpr ?_)
    rw [density_eq]; positivity
  rw [Filter.eventually_false_iff_eq_bot,ae_eq_bot] at n
  have := congrArg (fun m : Measure V => m (Icc 0 1 ×ˢ Icc 0 1)) n
  change volume (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = 0 at this
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc] at this
  norm_num at this

#print axioms area_haar
end Half
end
end Klein.Fuchs
