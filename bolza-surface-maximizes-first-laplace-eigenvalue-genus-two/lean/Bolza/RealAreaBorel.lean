import RealAreaPoint
import RealBasePoint
import RealCurveTopology

/-! The measurable space used for the hyperbolic area coincides with
the Borel structure of the compactified central fiber. This verifies
compatibility with the quotient topology of the two complex charts. -/
namespace Bolza.Geo.SheetArea
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Set Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] pointSpace

local instance curveSpace : MeasurableSpace base.Curve := borel base.Curve
local instance curveBorel : BorelSpace base.Curve := ⟨rfl⟩

private def enc : base.Curve → Bool × ℂ × ℂ := coordinates ∘ basePoint

private theorem enc_front (q : locusOf base.f) :
    enc (base.front q) = (false,q.val) ∧ base.front q ≠ none := by
  rw [front,aff_eq _ _ q.property]
  exact ⟨rfl,by simp⟩

private theorem enc_back (q : locusOf base.rev) (hn : q.val.1 ≠ 0) :
    enc (base.back q) = (false,reciprocal q.val) ∧ base.back q ≠ none := by
  have r : (q.val.2 / q.val.1^3)^2 = base.f q.val.1⁻¹ := by
    have e : q.val.2^2 = base.rev q.val.1 := q.property
    rw [div_pow,e,rev,← pow_mul]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hn)
  rw [back,Quintic.inf,if_neg hn,aff_eq _ _ r]
  simp only [reciprocal,one_div]
  exact ⟨rfl,by simp⟩

private theorem affine_open (U : Set (Bool × ℂ × ℂ)) (h : IsOpen U) :
    IsOpen ((enc ⁻¹' U) ∩ ({none} : Set base.Curve)ᶜ) := by
  rw [base.open_iff]
  constructor
  · have e : base.front ⁻¹' ((enc ⁻¹' U) ∩ ({none} : Set base.Curve)ᶜ) =
        (fun q : locusOf base.f => (false,q.val)) ⁻¹' U := by
      ext q
      exact (and_iff_left (enc_front q).2).trans (by rw [mem_preimage,(enc_front q).1]; rfl)
    rw [e]
    exact h.preimage (continuous_const.prodMk continuous_subtype_val)
  · rw [isOpen_iff_mem_nhds]
    intro q hq
    have hn : q.val.1 ≠ 0 := by
      intro e
      exact hq.2 (show base.back q = none by rw [back,Quintic.inf,if_pos e])
    have hu : (false,reciprocal q.val) ∈ U := by
      rw [← (enc_back q hn).1]
      exact hq.1
    have c : ContinuousAt (fun p : locusOf base.rev => (false,reciprocal p.val)) q :=
      continuousAt_const.prodMk ((reciprocal_analytic hn).continuousAt.comp
        continuous_subtype_val.continuousAt)
    filter_upwards [c (h.mem_nhds hu),
        continuous_subtype_val.fst.continuousAt.eventually_ne hn] with p hp he
    refine ⟨?_,(enc_back p he).2⟩
    change enc (base.back p) ∈ U
    rw [(enc_back p he).1]
    exact hp

theorem basePoint_measurable : Measurable basePoint := by
  rw [point_iff]
  change Measurable enc
  apply measurable_of_isOpen
  intro U h
  have h₁ := (affine_open U h).measurableSet
  have h₂ : MeasurableSet ({none} : Set base.Curve) := by
    simpa using (affine_open univ isOpen_univ).measurableSet.compl
  by_cases e : enc none ∈ U
  · have a : enc ⁻¹' U = ((enc ⁻¹' U) ∩ ({none} : Set base.Curve)ᶜ) ∪ {none} := by
      ext p
      cases p <;> simp [e]
    rw [a]
    exact h₁.union h₂
  · have a : enc ⁻¹' U = ((enc ⁻¹' U) ∩ ({none} : Set base.Curve)ᶜ) := by
      ext p
      cases p <;> simp [e]
    exact a.symm ▸ h₁

theorem basePoint_symm_measurable : Measurable basePoint.symm := by
  letI : MeasurableSingletonClass Point := ⟨singleton⟩
  apply measurable_of_measurable_on_compl_singleton none
  let u : {p : Point // p ≠ none} → locusOf base.f :=
    fun p => ⟨(abscissa p.val,ordinate p.val),curve_eq p.val⟩
  have m : Measurable u :=
    ((pointX.prodMk pointY).comp measurable_subtype_coe).subtype_mk
  have c : Continuous base.front := continuousOn_iff_continuous_restrict.mp base.aff_continuous
  have e : {p : Point | p ≠ none}.restrict basePoint.symm = base.front ∘ u := by
    funext p
    rcases p with ⟨_|p,h⟩
    · exact (h rfl).elim
    · rw [Function.comp_apply,front,aff_eq _ _ (u _).property]
      rfl
  rw [e]
  exact c.measurable.comp m

def borelEquiv : base.Curve ≃ᵐ Point where
  toEquiv := basePoint
  measurable_toFun := basePoint_measurable
  measurable_invFun := basePoint_symm_measurable

#print axioms borelEquiv
end
end Bolza.Geo.SheetArea
