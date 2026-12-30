import EighteenSphere
import SeventeenDet

/-! # The change of projective coordinate arising from a new basis

The ratio of the rows of a nonsingular matrix is a Möbius transformation.
The exceptional finite values on either side have zero Euclidean area. -/
namespace Bolza.Crossing.Stereo
open MeasureTheory Real Set
noncomputable section
set_option maxHeartbeats 2300000

variable (A : Frame)

def row (i : Fin 2) (z : ℂ) := A i 0 + A i 1*z
def action (z : ℂ) := row A 1 z / row A 0 z
def diff (z : ℂ) := A.det / (row A 0 z)^2
def good := {z | row A 0 z ≠ 0}

theorem good_meas : MeasurableSet (good A) :=
  (isOpen_ne_fun (show Continuous (row A 0) by unfold row; fun_prop) continuous_const).measurableSet

theorem det_id (x y : ℂ) :
    row A 1 x * row A 0 y - row A 1 y * row A 0 x = A.det * (x-y) := by
  unfold row
  rw [Matrix.det_fin_two]
  ring

theorem action_inj (h : A.det ≠ 0) : InjOn (action A) (good A) := by
  intro x hx y hy he
  change row A 0 x ≠ 0 at hx
  change row A 0 y ≠ 0 at hy
  have eq := (div_eq_div_iff hx hy).mp he
  have h' : A.det * (x-y) = 0 := by rw [← det_id, eq]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h)

theorem action_ae (h : A.det ≠ 0) :
    ∀ᵐ z : ℂ, z ∈ action A '' good A := by
  filter_upwards [show ∀ᵐ z : ℂ, z ≠ A 1 1 / A 0 1 from
    (Set.countable_singleton _).ae_not_mem _] with z hz
  have nz : A 1 1 - z*A 0 1 ≠ 0 := by
    intro he
    by_cases hp : A 0 1 = 0
    · rw [hp,mul_zero,sub_zero] at he
      exact h (by simp [Matrix.det_fin_two, hp,he])
    exact hz ((eq_div_iff hp).mpr (sub_eq_zero.mp he).symm)
  let x := (z*A 0 0 - A 1 0)/(A 1 1 - z*A 0 1)
  have hp : row A 0 x ≠ 0 := by
    intro eq
    apply h
    symm
    have hzero : row A 0 x * (A 1 1 - z*A 0 1) = 0 := by rw [eq,zero_mul]
    rw [show row A 0 x * (A 1 1 - z*A 0 1) = A.det by
      unfold row x; rw [Matrix.det_fin_two]; field_simp; ring] at hzero
    exact hzero.symm
  refine ⟨x,hp,(div_eq_iff hp).mpr ?_⟩
  unfold row x
  field_simp
  ring

theorem domain_ae (h : A.det ≠ 0) : ∀ᵐ z : ℂ, z ∈ good A := by
  filter_upwards [show ∀ᵐ z : ℂ, z ≠ -A 0 0 / A 0 1 from (Set.countable_singleton _).ae_not_mem _] with z hz
  intro he
  change row A 0 z = 0 at he
  by_cases hp : A 0 1 = 0
  · simp only [row, hp,zero_mul,add_zero] at he
    exact h (by simp [Matrix.det_fin_two, hp,he])
  exact hz ((eq_div_iff hp).mpr (by unfold row at he; linear_combination he))

theorem deriv_action {z : ℂ} (hz : z ∈ good A) :
    HasDerivAt (action A) (diff A z) z := by
  have d (i : Fin 2) : HasDerivAt (row A i) (A i 1) z := by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (A i 1)).const_add (A i 0)
  change row A 0 z ≠ 0 at hz
  unfold diff
  rw [show A.det = A 1 1 * row A 0 z - row A 1 z * A 0 1 by
    unfold row; rw [Matrix.det_fin_two]; ring]
  exact (d 1).div (d 0) hz

theorem jacobian {z : ℂ} (hz : z ∈ good A) :
    |(fderiv ℝ (action A) z).det| = ‖diff A z‖^2 := by
  have e (v : ℂ) : fderiv ℝ (action A) z v = v * diff A z := by
    rw [((deriv_action A hz).hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  rw [Bolza.Tube.det_columns,e,e,one_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub,zero_add,neg_mul,sub_neg_eq_add,←sq]
  exact abs_of_nonneg (by positivity)

theorem plane (h : A.det ≠ 0) (f : ℂ → ENNReal) :
    (∫⁻ z : ℂ, ENNReal.ofReal (‖diff A z‖^2) * f (action A z)) =
      ∫⁻ z : ℂ, f z := by
  have d : ∀ z ∈ good A, HasFDerivWithinAt (action A) (fderiv ℝ (action A) z) (good A) z :=
    fun z hz => ((deriv_action A hz).hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have m := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (good_meas A) d (action_inj A h) f
  rw [Measure.restrict_eq_self_of_ae_mem (action_ae A h),
    Measure.restrict_eq_self_of_ae_mem (domain_ae A h)] at m
  rw [m]
  apply lintegral_congr_ae
  filter_upwards [domain_ae A h] with z hz
  rw [jacobian A hz]

variable {Y : Geo.Quintic} {ν : Measure Y.Curve} {P : JetPair ν}

theorem jac_formula {p : Y.Curve} {z t : ℂ} {Γ y : ℂ → ℂ}
    (hn : t ≠ 0) (hy : AnalyticAt ℂ y z) (hw : y z ≠ 0) (hz : z ∈ good A)
    (hjet : ∀ α r, r ≤ 5 → P.u α r p = t^(r+1) * reframe A (quinticJets Γ y) α r z) :
    P.u 0 0 p ≠ 0 ∧ P.affine p = action A z ∧
      P.jac p = 2*‖t‖^2 * ‖diff A z‖^2 := by
  change row A 0 z ≠ 0 at hz
  have u (i : Fin 2) : P.u i 0 p = t * row A i z / y z := by
    rw [hjet i 0 (by decide)]
    simp [reframe, Matrix.mulVec, dotProduct, Fin.sum_univ_two, quinticJets,Bracket.D,
      row,div_eq_mul_inv]
    ring
  have h := B_scaled_quintic hjet 1 (by decide) (by decide)
  rw [local_first Γ hy hw] at h
  refine ⟨by rw [u]; exact div_ne_zero (mul_ne_zero hn hz) hw,?_,?_⟩
  · rw [JetPair.affine,u,u,action]
    field_simp
    ring
  · rw [JetPair.jac,h,u,diff]
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    have n₁ := norm_ne_zero_iff.mpr hn
    have n₂ := norm_ne_zero_iff.mpr hw
    have n₃ := norm_ne_zero_iff.mpr hz
    field_simp
    ring

def baseX (Y : Geo.Quintic) : Y.Curve → ℂ
  | none => 0
  | some a => a.val.1

/-- The untransformed two-sheet integration rule on a quintic.
Here t converts the affine coordinate to a unit tangent frame. -/
structure MonicArea (P : JetPair ν) (A : Frame) where
  t : Y.Curve → ℂ
  nondegenerate : A.det ≠ 0
  meas : ∀ i, Measurable (P.u i 0)
  meas₁ : ∀ i, Measurable (P.u i 1)
  regular : ∀ᵐ x ∂ν, t x ≠ 0 ∧ baseX Y x ∈ good A ∧
    ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y (baseX Y x) ∧ y (baseX Y x) ≠ 0 ∧
    ∀ α r, r ≤ 5 → P.u α r x = t x^(r+1) * reframe A (quinticJets Γ y) α r (baseX Y x)
  sheets : ∀ f : ℂ → ENNReal, Measurable f →
    (∫⁻ x, ENNReal.ofReal (2*‖t x‖^2) * f (baseX Y x) ∂ν) =
      ENNReal.ofReal (1/π) * ∫⁻ z : ℂ, f z

namespace MonicArea
variable {A} (a : MonicArea P A)
include a

theorem identify : ∀ᵐ x ∂ν, P.u 0 0 x ≠ 0 ∧ P.affine x = action A (baseX Y x) ∧
    P.jac x = 2*‖a.t x‖^2 * ‖diff A (baseX Y x)‖^2 := by
  filter_upwards [a.regular] with x hx
  obtain ⟨ht,hz,Γ,y,hy,hn,h⟩ := hx
  exact jac_formula A ht hy hn hz h

theorem law : CanonicalArea P := by
  refine ⟨a.meas,a.identify.mono (fun _ h => h.1),?_,?_⟩
  · have m : Measurable (fun x => B 1 P.u 0 1 x) := by
      have m₀ := a.meas
      have m₁ := a.meas₁
      norm_num [B, Finset.sum_range_succ]
      exact ((measurable_const.mul (m₀ 0)).mul (m₁ 1)).add
        (((measurable_const.mul (m₁ 0)).mul (m₀ 1)).neg)
    exact (m.norm.pow_const (2:ℕ)).div (measurable_const.mul ((a.meas 0).norm.pow_const (4:ℕ)))
  · ext s hs
    have ma : Measurable P.affine := (a.meas 1).div (a.meas 0)
    let f := s.indicator (fun _ : ℂ => (1 : ENNReal))
    have mf : Measurable f := measurable_const.indicator hs
    have m : Measurable (fun z => ENNReal.ofReal (‖diff A z‖^2) * f (action A z)) := by
      apply Measurable.mul
      · unfold diff row
        fun_prop
      · exact mf.comp (show Measurable (action A) by unfold action row; fun_prop)
    have v := a.sheets _ m
    rw [plane A a.nondegenerate f] at v
    unfold f at v
    rw [lintegral_indicator hs, setLIntegral_one] at v
    rw [Measure.map_apply ma hs,withDensity_apply _ (ma hs), Measure.smul_apply, smul_eq_mul,← v,
      ← lintegral_indicator (ma hs)]
    apply lintegral_congr_ae
    filter_upwards [a.identify] with x hx
    by_cases he : P.affine x ∈ s
    · rw [indicator_of_mem (show x ∈ P.affine ⁻¹' s from he),
        indicator_of_mem (show action A (baseX Y x) ∈ s by rw [← hx.2.1]; exact he),
        hx.2.2, ENNReal.ofReal_mul (by positivity), mul_one]
    · rw [indicator_of_not_mem (show x ∉ P.affine ⁻¹' s from he),
        indicator_of_not_mem (show action A (baseX Y x) ∉ s by rw [← hx.2.1]; exact he),
        mul_zero,mul_zero]

end MonicArea
end
end Bolza.Crossing.Stereo

/-! # The two sheets of the compactified quintic

The coordinate t converts differentiation in the affine coordinate
to differentiation along a unit frame. On each regular sheet the
probability area in that coordinate is dA/(4π|t|²). -/
namespace Bolza.Crossing.Stereo
open MeasureTheory Real Set ChartTensor
noncomputable section
set_option maxHeartbeats 390000
variable {Y : Geo.Quintic} {ν : Measure Y.Curve} {P : JetPair ν}
    {A : Frame} {C : Change}

theorem frame_det (h : Compatible A C) : A.det ≠ 0 := by
  have hh : Function.Injective A.mulVec := by
    intro a b he
    have eq : coordinates a = coordinates b := by rw [← h a,← h b,he]
    funext i
    fin_cases i
    · exact congrFun eq false
    · exact congrFun eq true
  exact (A.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hh)).ne_zero

def weight (t : ℂ) := ENNReal.ofReal (1/(4*π*‖t‖^2))
def lift (Y : Geo.Quintic) (z w : ℂ) := Y.aff (z,w)

structure Sheets (ν : Measure Y.Curve) where
  t : Y.Curve → ℂ
  root : ℂ → ℂ
  square : ∀ z, (root z)^2 = Y.f z
  nonzero : ∀ z w, w^2 = Y.f z → w ≠ 0 → t (Y.aff (z,w)) ≠ 0
  base_meas : Measurable (baseX Y)
  t_meas : Measurable (fun x => ‖t x‖)
  area : ∀ f : Y.Curve → ENNReal, Measurable f →
    (∫⁻ x, f x ∂ν) = ∫⁻ z : ℂ,
      weight (t (lift Y z (root z))) * f (lift Y z (root z)) +
      weight (t (lift Y z (-root z))) * f (lift Y z (-root z))

namespace Sheets
variable (s : Sheets ν)
include s

theorem one {z w : ℂ} (hw : w^2 = Y.f z) (hn : w ≠ 0) (f : ℂ → ENNReal) :
    weight (s.t (lift Y z w)) *
      (ENNReal.ofReal (2*‖s.t (lift Y z w)‖^2) * f (baseX Y (lift Y z w))) =
    ENNReal.ofReal (1/(2*π)) * f z := by
  have ne : ‖s.t (lift Y z w)‖ ≠ 0 := norm_ne_zero_iff.mpr (s.nonzero z w hw hn)
  have hx : baseX Y (lift Y z w) = z := by unfold lift; rw [Y.aff_eq (z,w) hw]; rfl
  rw [hx, ← mul_assoc, weight, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp
  ring

theorem push (f : ℂ → ENNReal) (mf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (2*‖s.t x‖^2) * f (baseX Y x) ∂ν) =
      ENNReal.ofReal (1/π) * ∫⁻ z : ℂ, f z := by
  have m : Measurable (fun x => ENNReal.ofReal (2*‖s.t x‖^2) * f (baseX Y x)) :=
    (measurable_const.mul (s.t_meas.pow_const (2:ℕ))).ennreal_ofReal.mul (mf.comp s.base_meas)
  rw [s.area _ m, ← lintegral_const_mul _ mf]
  apply lintegral_congr_ae
  have fs : {z | Y.f z = 0}.Finite := (Y.horner.count Y.simple).1
  filter_upwards [fs.countable.ae_not_mem volume] with z hz
  have hn : s.root z ≠ 0 := fun e => hz (by
    rw [← s.square,e]; norm_num)
  have he : (-s.root z)^2 = Y.f z := by rw [neg_sq,s.square]
  rw [s.one (s.square z) hn f,s.one he (neg_ne_zero.mpr hn) f,
    ← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity),
    show 1/(2*π) + 1/(2*π) = 1/π by ring]

theorem avoid [NoAtoms ν] (b : ℂ) : ∀ᵐ x ∂ν, baseX Y x ≠ b := by
  let ex : Set Y.Curve := {Y.aff (b,s.root b),Y.aff (b,-s.root b)}
  have fin : ex.Finite := (Set.finite_singleton _).insert _
  filter_upwards [regular_ae ν,fin.countable.ae_not_mem ν] with x hx hn
  obtain ⟨z,w,hw,_,rfl⟩ := hx
  intro eq
  have h : z = b := by rw [Y.aff_eq (z,w) hw] at eq; exact eq
  subst z
  apply hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans (s.square b).symm) with h|h <;>
    simp [ex,h]

theorem toMonic [NoAtoms ν] (h : Compatible A C)
    (m : ∀ i, Measurable (P.u i 0)) (m₁ : ∀ i, Measurable (P.u i 1))
    (jets : ∀ z w, w^2 = Y.f z → w ≠ 0 →
      ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
        s.t (Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z) :
    Nonempty (MonicArea P A) := by
  refine ⟨⟨s.t,frame_det h,m,m₁,?_,s.push⟩⟩
  filter_upwards [regular_ae ν,s.avoid (-A 0 0 / A 0 1)] with x hx hex
  obtain ⟨z,w,hw,hn,rfl⟩ := hx
  have he : baseX Y (Y.aff (z,w)) = z := by rw [Y.aff_eq (z,w) hw]; rfl
  rw [he] at hex ⊢
  obtain ⟨Γ,y,hy,hw',j⟩ := jets z w hw hn
  refine ⟨s.nonzero z w hw hn,?_,Γ,y,hy,by rwa [hw'],j⟩
  intro he
  change row A 0 z = 0 at he
  by_cases hp : A 0 1 = 0
  · simp only [row, hp,zero_mul,add_zero] at he
    exact frame_det h (by simp [Matrix.det_fin_two,hp,he])
  exact hex ((eq_div_iff hp).mpr (by unfold row at he; linear_combination he))

end Sheets
end
end Bolza.Crossing.Stereo

namespace Bolza.Crossing.Stereo
open MeasureTheory Real Set ChartTensor
noncomputable section
set_option maxHeartbeats 390000

/-- Principal and opposite square roots give a measurable parametrization
of the two sheets. The branch locus is null for planar area. -/
def principal (Y : Geo.Quintic) (z : ℂ) := Y.f z ^ (1/2 : ℂ)

theorem principal_sq (Y : Geo.Quintic) (z : ℂ) : principal Y z ^ 2 = Y.f z := by
  rw [principal,← Complex.cpow_nat_mul, show ((2:ℕ):ℂ) * (1/2:ℂ) = 1 by norm_num,Complex.cpow_one]

local instance curveBorelInstance (Y : Geo.Quintic) : BorelSpace Y.Curve := ⟨rfl⟩

theorem base_meas (Y : Geo.Quintic) : Measurable (baseX Y) := by
  apply measurable_of_continuousOn_compl_singleton (none : Y.Curve)
  rintro (_|p) hp
  · exact False.elim (hp rfl)
  · apply ContinuousAt.continuousWithinAt
    rw [← Y.front_some p, ← Y.front_open.continuousAt_iff]
    have he : baseX Y ∘ Y.front = fun z => z.val.1 := by
      funext z
      rw [Function.comp_apply,Y.front_some]
      rfl
    rw [he]
    exact (continuous_fst.comp continuous_subtype_val).continuousAt

def branch (Y : Geo.Quintic) (b : Bool) (z : ℂ) :=
  lift Y z (if b then principal Y z else -principal Y z)

theorem branch_meas (Y : Geo.Quintic) (b : Bool) : Measurable (branch Y b) := by
  let r (z : ℂ) := if b then principal Y z else -principal Y z
  have hm : Measurable (principal Y) := Y.continuous_f.measurable.pow_const _
  have hr : Measurable r := by cases b; exact hm.neg; exact hm
  have e (z : ℂ) : (z,r z) ∈ Geo.Quintic.locusOf Y.f := by
    change r z ^ 2 = Y.f z
    cases b <;> simp [r,principal_sq]
  let v : ℂ → Geo.Quintic.locusOf Y.f := fun z => ⟨(z,r z),e z⟩
  have mv : Measurable v := (measurable_id.prodMk hr).subtype_mk (p := fun w => w ∈ Geo.Quintic.locusOf Y.f) (h := e)
  have em : branch Y b = Y.front ∘ v := by
    funext z
    change Y.aff (z,r z) = Y.aff (z,r z)
    rfl
  rw [em]
  exact Y.front_open.continuous.measurable.comp mv

variable {Y : Geo.Quintic}
def jacWeight (t : Y.Curve → ℂ) (b : Bool) (z : ℂ) := weight (t (branch Y b z))

def part (t : Y.Curve → ℂ) (b : Bool) : Measure Y.Curve :=
  (volume.withDensity (jacWeight t b)).map (branch Y b)

def sheetMeasure (t : Y.Curve → ℂ) : Measure Y.Curve := part t true + part t false

theorem term_meas {t : Y.Curve → ℂ} (ht : Measurable (fun x => ‖t x‖)) (b : Bool) :
    Measurable (jacWeight t b) := by
  have hm : Measurable (fun z => ‖t (branch Y b z)‖) := ht.comp (branch_meas Y b)
  exact (measurable_const.div (measurable_const.mul (hm.pow_const (2:ℕ)))).ennreal_ofReal

def sheets {ν : Measure Y.Curve} (t : Y.Curve → ℂ) (hm : Measurable (fun x => ‖t x‖))
    (hn : ∀ z w, w^2 = Y.f z → w ≠ 0 → t (Y.aff (z,w)) ≠ 0)
    (hv : ν = sheetMeasure t) : Sheets ν where
  t := t
  root := principal Y
  square := principal_sq Y
  nonzero := hn
  base_meas := base_meas Y
  t_meas := hm
  area := by
    intro f hf
    have hf' (b : Bool) : Measurable (fun z => f (branch Y b z)) := hf.comp (branch_meas Y b)
    rw [hv,sheetMeasure,part,part,lintegral_add_measure,
      lintegral_map hf (branch_meas Y true),lintegral_map hf (branch_meas Y false),
      lintegral_withDensity_eq_lintegral_mul _ (term_meas hm true) (hf' true),
      lintegral_withDensity_eq_lintegral_mul _ (term_meas hm false) (hf' false)]
    simp only [Pi.mul_apply]
    exact (lintegral_add_left ((term_meas hm true).mul (hf' true))
      (fun z => jacWeight t false z * f (branch Y false z))).symm

theorem area_of_sheets {ν : Measure Y.Curve} [NoAtoms ν] {P : JetPair ν}
    {A : Frame} {C : Change} (h : Compatible A C)
    (m : ∀ i, Measurable (P.u i 0)) (m₁ : ∀ i, Measurable (P.u i 1))
    (t : Y.Curve → ℂ) (hm : Measurable (fun x => ‖t x‖))
    (hn : ∀ z w, w^2 = Y.f z → w ≠ 0 → t (Y.aff (z,w)) ≠ 0)
    (hv : ν = sheetMeasure t)
    (jets : ∀ z w, w^2 = Y.f z → w ≠ 0 →
      ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
        t (Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z) :
    AreaLaw P := by
  obtain ⟨a⟩ := (sheets t hm hn hv).toMonic h m m₁ jets
  exact a.law.law

#print axioms area_of_sheets
end
end Bolza.Crossing.Stereo

namespace Bolza.Crossing.Stereo
open MeasureTheory Real Set ChartTensor
noncomputable section
set_option maxHeartbeats 370000
variable {Y : Geo.Quintic} {ν : Measure Y.Curve} {P : JetPair ν} {A : Frame} {C : Change}

/-- Isometry of the linear combinations of the two sections in the unit frame. -/
def IsometricPair (P : JetPair ν) : Prop :=
  ∀ x : Pair ℂ, mass x = ∫ p, ‖contract (liftAt P p) id x‖^2 ∂ν

theorem IsometricPair.normalized (h : IsometricPair P) (i : Fin 2) :
    (∫ p, ‖P.u i 0 p‖^2 ∂ν) = 1 := by
  fin_cases i
  · simpa [mass,both,square,contract,liftAt,vec,unit] using (h (unit false)).symm
  · simpa [mass,both,square,contract,liftAt,vec,unit] using (h (unit true)).symm

namespace Sheets
variable (s : Sheets ν)
include s

theorem transfer (g : ℂ → ℝ) (mg : Measurable g) (ng : ∀ z, 0 ≤ g z) :
    (∫ x, (2*‖s.t x‖^2) * g (baseX Y x) ∂ν) = (1/π) * ∫ z : ℂ, g z := by
  have m : Measurable (fun x => (2*‖s.t x‖^2) * g (baseX Y x)) :=
    (measurable_const.mul (s.t_meas.pow_const (2:ℕ))).mul (mg.comp s.base_meas)
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    fun x => mul_nonneg (by positivity) (ng (baseX Y x))) m.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall ng) mg.aestronglyMeasurable]
  have he (x : Y.Curve) : ENNReal.ofReal (2*‖s.t x‖^2 * g (baseX Y x)) =
      ENNReal.ofReal (2*‖s.t x‖^2) * ENNReal.ofReal (g (baseX Y x)) :=
    ENNReal.ofReal_mul (by positivity)
  simp_rw [he]
  rw [s.push (fun z => ENNReal.ofReal (g z)) mg.ennreal_ofReal,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

theorem gram [NoAtoms ν] (h : Compatible A C) (hi : IsometricPair P)
    (jets : ∀ z w, w^2 = Y.f z → w ≠ 0 →
      ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → P.u α r (Y.aff (z,w)) =
        s.t (Y.aff (z,w))^(r+1) * reframe A (quinticJets Γ y) α r z) (x : Pair ℂ) :
    mass (C x) = (∫ z : ℂ, ‖x false + x true*z‖^2 / ‖Y.f z‖)/(2*π) := by
  let f (z : ℂ) := ‖x false + x true*z‖^2 / ‖Y.f z‖
  let g (z : ℂ) := (1/2:ℝ)* f z
  have mf : Measurable g := by
    have m : Measurable (fun z : ℂ => ‖x false + x true*z‖^2) := by fun_prop
    exact measurable_const.mul (m.div Y.continuous_f.measurable.norm)
  have eq : (fun p => ‖contract (liftAt P p) id (C x)‖^2) =ᵐ[ν]
      fun p => 2*‖s.t p‖^2 * g (baseX Y p) := by
    filter_upwards [regular_ae ν] with p hp
    obtain ⟨z,w,hw,hn,rfl⟩ := hp
    obtain ⟨Γ,y,_,hy,hj⟩ := jets z w hw hn
    have b := basis_conversion P A C h hj
    have e : contract (liftAt P (Y.aff (z,w))) id (C x) =
        s.t (Y.aff (z,w)) * (x false + x true*z) / w := by
      rw [dot,b,hy]
      simp [contract,vec,div_eq_mul_inv]
      ring
    have h₀ : baseX Y (Y.aff (z,w)) = z := by rw [Y.aff_eq (z,w) hw]; rfl
    rw [e,h₀,norm_div,norm_mul,div_pow,mul_pow]
    dsimp only [g,f]
    rw [← hw,norm_pow]
    ring
  rw [hi (C x),integral_congr_ae eq,s.transfer g mf (by intro z; unfold g f; positivity)]
  unfold g f
  rw [integral_const_mul]
  ring

#print axioms gram
end Sheets
end
end Bolza.Crossing.Stereo
