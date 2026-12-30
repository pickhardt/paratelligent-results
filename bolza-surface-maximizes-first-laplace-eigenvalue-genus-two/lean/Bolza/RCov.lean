import PContour
import RealAreaPoint
import HSheetScale

/-! # Area substitution on the two Bolza sheets

The projection to x need not be injective on an annulus. Split its
domain according to the actual ordinate. The two pieces are measurable
even across the cut of the chosen square root. Each has injective
projection, and away from the branch locus they are disjoint.
-/
namespace Bolza.Geo.Pole
open PeriodSym.Curve MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 13000

variable {S : Set ℂ} {X Y : ℂ → ℂ}

private def side (S : Set ℂ) (X Y : ℂ → ℂ) (i : Bool) : Set ℂ :=
  S ∩ {t | Y t = SheetArea.y i (X t)}

private theorem side_meas (m : MeasurableSet S)
    (anX : ∀ t ∈ S, AnalyticAt ℂ X t) (anY : ∀ t ∈ S, AnalyticAt ℂ Y t)
    (i : Bool) : MeasurableSet (side S X Y i) := by
  classical
  have cx : ContinuousOn X S := fun t ht => (anX t ht).continuousAt.continuousWithinAt
  have cy : ContinuousOn Y S := fun t ht => (anY t ht).continuousAt.continuousWithinAt
  have my : Measurable (SheetArea.y i) := by
    cases i
    · exact SheetArea.sheet_meas.neg
    · exact SheetArea.sheet_meas
  have h := m.inter (measurableSet_eq_fun
    (cy.measurable_piecewise (continuousOn_const (c:=(0:ℂ))) m)
    (my.comp (cx.measurable_piecewise (continuousOn_const (c:=(0:ℂ))) m)))
  convert h using 1
  ext t
  by_cases e : t ∈ S <;> simp [side,e]

private theorem side_inj (inj : InjOn (fun t => (X t,Y t)) S) (i : Bool) :
    InjOn X (side S X Y i) := by
  intro z hz w hw e
  have yz : Y z = SheetArea.y i (X z) := hz.2
  have yw : Y w = SheetArea.y i (X w) := hw.2
  exact inj hz.1 hw.1 (Prod.ext e (yz.trans ((congrArg _ e).trans yw.symm)))

private theorem side_split (eq : ∀ t ∈ S, Y t ^ 2 = P (X t))
    (reg : ∀ t ∈ S, Y t ≠ 0) :
    side S X Y true ∪ side S X Y false = S ∧
      Disjoint (side S X Y true) (side S X Y false) := by
  constructor
  · refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro t ht
    have f : (Y t - sheet (X t)) * (Y t + sheet (X t)) = 0 := by
      rw [mul_comm,← sq_sub_sq,eq t ht,sheet_sq,P,sub_self]
    rcases mul_eq_zero.mp f with e|e
    · exact Or.inl ⟨ht,sub_eq_zero.mp e⟩
    · exact Or.inr ⟨ht,eq_neg_of_add_eq_zero_left e⟩
  · apply Set.disjoint_left.mpr
    intro t ht hf
    have u : Y t = sheet (X t) := ht.2
    have v : Y t = -sheet (X t) := hf.2
    apply reg t ht.1
    linear_combination (u + v) / 2

variable (m : MeasurableSet S)
    (anX : ∀ t ∈ S, AnalyticAt ℂ X t) (anY : ∀ t ∈ S, AnalyticAt ℂ Y t)
    (inj : InjOn (fun t => (X t,Y t)) S)
    (H : ℂ → ℂ → ℂ)
    (support : ∀ x y, y ^ 2 = P x → y ≠ 0 → H x y ≠ 0 → ∃ t ∈ S, X t = x ∧ Y t = y)
    (int : ∀ i : Bool, Integrable (fun x => H x (SheetArea.y i x)))

include m anX anY inj support int in
private theorem side_integral (i : Bool) :
    IntegrableOn (fun t => (‖deriv X t‖^2 : ℝ) • H (X t) (Y t)) (side S X Y i) ∧
    (∫ x : ℂ, H x (SheetArea.y i x)) =
      ∫ t in side S X Y i, (‖deriv X t‖^2 : ℝ) • H (X t) (Y t) := by
  let A := side S X Y i
  let f (x : ℂ) := H x (SheetArea.y i x)
  have ma := side_meas m anX anY i
  have ja := side_inj inj i
  have d : ∀ t ∈ A, HasFDerivWithinAt X (fderiv ℝ X t) A t :=
    fun t ht => ((anX t ht.1).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ma d ja f).mp
    (int i).integrableOn
  have e : (fun t => |(fderiv ℝ X t).det| • f (X t)) =ᵐ[volume.restrict A]
      (fun t => (‖deriv X t‖^2 : ℝ) • H (X t) (Y t)) := by
    filter_upwards [ae_restrict_mem ma] with t ht
    rw [Crossing.Sheet.det_deriv (anX t ht.1).differentiableAt,
      show Y t = SheetArea.y i (X t) from ht.2]
  have full : (∫ x in X '' A, f x) = ∫ x, f x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [SheetArea.regular_plane] with x nx
    intro outside
    apply Classical.byContradiction
    intro ne
    have ny : SheetArea.y i x ≠ 0 := by
      intro h
      exact nx (by rw [← SheetArea.equation i x,h]; norm_num)
    obtain ⟨t,ht,hx,hy⟩ := support x _ (SheetArea.equation i x) ny ne
    exact outside ⟨t,⟨ht,hy.trans (congrArg _ hx.symm)⟩,hx⟩
  refine ⟨Integrable.congr hi e,?_⟩
  change (∫ x, f x) = _
  rw [←full,integral_image_eq_integral_abs_det_fderiv_smul volume ma d ja f,
    integral_congr_ae e]

include m anX anY inj support int in
theorem parameter_integral (eq : ∀ t ∈ S, Y t ^ 2 = P (X t))
    (reg : ∀ t ∈ S, Y t ≠ 0) :
    (∫ x : ℂ, H x (SheetArea.y true x)) + (∫ x : ℂ, H x (SheetArea.y false x)) =
      ∫ t in S, (‖deriv X t‖^2 : ℝ) • H (X t) (Y t) := by
  obtain ⟨u,d⟩ := side_split eq reg
  obtain ⟨h₁,e₁⟩ := side_integral m anX anY inj H support int true
  obtain ⟨h₂,e₂⟩ := side_integral m anX anY inj H support int false
  rw [e₁,e₂,←setIntegral_union d (side_meas m anX anY false) h₁ h₂,u]

theorem annulus_integral {a b : ℝ} (_ha : 0 < a) (_hab : a < b) (X Y : ℂ → ℂ)
    (anX : ∀ t ∈ {t : ℂ | ‖t‖ ∈ Set.Icc a b}, AnalyticAt ℂ X t)
    (anY : ∀ t ∈ {t : ℂ | ‖t‖ ∈ Set.Icc a b}, AnalyticAt ℂ Y t)
    (eq : ∀ t ∈ {t : ℂ | ‖t‖ ∈ Set.Icc a b}, Y t ^ 2 = P (X t))
    (reg : ∀ t ∈ {t : ℂ | ‖t‖ ∈ Set.Icc a b}, Y t ≠ 0)
    (inj : Set.InjOn (fun t => (X t,Y t)) {t : ℂ | ‖t‖ ∈ Set.Icc a b})
    (H : ℂ → ℂ → ℂ)
    (support : ∀ x y, y ^ 2 = P x → y ≠ 0 → H x y ≠ 0 →
      ∃ t ∈ {t : ℂ | ‖t‖ ∈ Set.Icc a b}, X t = x ∧ Y t = y)
    (int : ∀ i : Bool, Integrable (fun x => H x (SheetArea.y i x))) :
    (∫ x : ℂ, H x (SheetArea.y true x)) + (∫ x : ℂ, H x (SheetArea.y false x)) =
      ∫ t in {t : ℂ | ‖t‖ ∈ Set.Icc a b}, (‖deriv X t‖^2 : ℝ) • H (X t) (Y t) := by
  exact parameter_integral (measurable_norm measurableSet_Icc) anX anY inj H support int eq reg

#print axioms parameter_integral
#print axioms annulus_integral
end
end Bolza.Geo.Pole
