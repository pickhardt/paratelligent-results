import JClassical
import KRepresent
import GAreaTransport
import HChosen

/-! # Changing the quintic representative of a marked disk

Pullback by the marking is a surjective isometry on real L². Composing
the coefficient map of the Hilbert basis with its inverse transports the
whole basis. The pulled-back eigenfunctions have identical expressions
in the transported centered charts, so their eigenvalues are unchanged.
-/
namespace Bolza
open MeasureTheory Quasi.Surface
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 21000

namespace Quasi.Surface.DiskBasis
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} {τ : Measure Y} {u : Y → ℂ → Y}

omit [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y] in
private def pullL2 (e : X ≃ᵐ Y) (h : MeasurePreserving e μ τ) :
    Lp ℝ 2 τ ≃ₗᵢ[ℝ] Lp ℝ 2 μ := by
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e h) ?_
  intro f
  let b := Lp.compMeasurePreserving e.symm (h.symm e) f
  refine ⟨b,Lp.ext ?_⟩
  have k : ∀ᵐ y ∂τ, b y = f (e.symm y) := Lp.coeFn_compMeasurePreserving f (h.symm e)
  filter_upwards [Lp.coeFn_compMeasurePreserving b h,
    h.quasiMeasurePreserving.ae k] with x hx bx
  exact hx.trans (bx.trans (congrArg f (e.symm_apply_apply x)))

def pullback (v : DiskBasis τ u) (e : X ≃ₜ Y) (h : MeasurePreserving e μ τ) :
    DiskBasis μ (transported e u) := by
  let E := pullL2 e.toMeasurableEquiv h
  let b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ) := .ofRepr (E.symm.trans v.basis.repr)
  have vb (i : ℕ) : ∀ᵐ x ∂μ, b i x = v.basis i (e x) := by
    have be : b i = E (v.basis i) := rfl
    rw [be]
    exact Lp.coeFn_compMeasurePreserving (v.basis i) h
  have chart (i : ℕ) (x : X) : (v.φ i ∘ e) ∘ transported e u x = v.φ i ∘ u (e x) := by
    funext z
    simp only [Function.comp_apply,transported,e.apply_symm_apply]
  refine ⟨b,?_,v.lam,v.ordered,fun i => v.φ i ∘ e,?_,?_,?_⟩
  · filter_upwards [vb 0,h.quasiMeasurePreserving.ae v.constant] with x hx cx
    exact hx.trans cx
  · intro i
    filter_upwards [vb (i+1),h.quasiMeasurePreserving.ae (v.version i)] with x hx vx
    exact hx.trans vx
  · intro i x
    rw [chart]
    exact v.smooth i (e x)
  · intro i x
    rw [chart]
    exact v.equation i (e x)

#print axioms pullback
end Quasi.Surface.DiskBasis

namespace Geo
open Crossing
open scoped Bolza.Crossing

theorem transfer_basis {P Q : Quintic} (t : UniformDisk P)
    (v : DiskBasis (area t.ν) t.cover) (ot : OrdinaryProjection P t.cover)
    (eq : P.moduli = Q.moduli) :
    ∃ (t' : UniformDisk Q) (v' : DiskBasis (area t'.ν) t'.cover),
      OrdinaryProjection Q t'.cover ∧ v'.lam 0 = v.lam 0 := by
  obtain ⟨e,h⟩ := lift_model t.centered ((ordinary_iff_forward t.centered).mp ot) eq
  let ν := t.ν.comap e.toMeasurableEquiv
  have mp : MeasurePreserving e ν t.ν := by
    refine ⟨e.measurable,?_⟩
    unfold ν
    rw [← MeasurableEquiv.map_symm]
    exact e.toMeasurableEquiv.symm.map_symm_map (μ := t.ν)
  have prob : IsProbabilityMeasure ν := by
    constructor
    exact (mp.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans t.prob.measure_univ
  have c := transported_centered e t.cover t.centered
  let t' : UniformDisk Q := ⟨ν,prob,transported e t.cover,c,transported_chart e t.cover t.charts⟩
  have ma : MeasurePreserving e (area ν) (area t.ν) := mp.smul_measure _
  exact ⟨t',v.pullback e ma,(ordinary_iff_forward c).mpr h,rfl⟩

#print axioms transfer_basis
end Geo
end
end Bolza
