import RealBranch
import RealConformal

/-! # Exceptional points of the quintic projection -/
namespace Bolza.Geo.Quintic
open MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

theorem ordinary_ae {X : Type} [MeasurableSpace X] (μ : Measure X) [NoAtoms μ]
    (P : Quintic) (j : X → P.Curve) (h : Function.Injective j) :
    ∀ᵐ x ∂μ, j x ≠ none ∧ P.f (P.xCoord (j x)) ≠ 0 := by
  let E : Set P.Curve := insert none ((fun z => P.aff (z,0)) '' {z | P.f z = 0})
  have fin : E.Finite := (((P.horner.count P.simple).1).image _).insert _
  have ae : ∀ᵐ x ∂μ, j x ∉ E := by
    rw [ae_iff]
    simpa only [not_not] using (fin.preimage h.injOn).measure_zero μ
  filter_upwards [ae] with x hx
  constructor
  · rintro e
    exact hx (e.symm ▸ (mem_insert _ _ : (none : P.Curve) ∈ E))
  · intro z
    apply hx
    cases e : j x with
    | none => exact mem_insert _ _
    | some t =>
      rw [e] at z
      have f : P.f t.val.1 = 0 := z
      have v : t.val.2 = 0 := by simpa using t.property.trans f
      refine mem_insert_of_mem _ ⟨t.val.1,f,?_⟩
      change P.aff (t.val.1,0) = some t
      rw [← v,Prod.mk.eta,P.aff_eq _ t.property]

#print axioms ordinary_ae
end
end Bolza.Geo.Quintic
