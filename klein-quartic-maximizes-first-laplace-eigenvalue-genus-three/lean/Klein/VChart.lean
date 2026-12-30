import VCayley
import VForms

/-! Pull an ordinary projective immersion in the upper half-plane back to
the disk. The compact target has its standard affine charts. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric Filter
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000


def UpperImmersion (p : ℂ → KleinCurve) : Prop :=
  ∀ x : ℂ, 0 < x.im → ∃ (U : Set ℂ) (j : Fin 3), IsOpen U ∧ x ∈ U ∧
    (∀ z ∈ U, (p z).val j j ≠ 0) ∧
    (∀ i, DifferentiableOn ℂ (fun z => AffineMap.coords j (p z) i) U) ∧
    ∀ z ∈ U, ∃ i, _root_.deriv (fun t => AffineMap.coords j (p t) i) z ≠ 0

def UpperImmersion.pull {p : ℂ → KleinCurve} (h : UpperImmersion p) : AffineMap where
  point := p ∘ upperPoint
  charts := by
    intro x hx
    obtain ⟨U,j,o,m,n,hol,r⟩ := h _ (upper_pos hx)
    have v : {z : ℂ | ‖z‖ < 1} ∩ upperPoint ⁻¹' U ∈ 𝓝 x :=
      inter_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
        ((upper_diff hx).continuousAt.preimage_mem_nhds (o.mem_nhds m))
    obtain ⟨V,sub,e,u⟩ := _root_.mem_nhds_iff.mp v
    refine ⟨V,j,e,u,fun z hz => n _ (sub hz).2,?_,?_⟩
    · intro i z hz
      have d := (hol i).differentiableAt (o.mem_nhds (show upperPoint z ∈ U from (sub hz).2))
      exact (d.comp z (upper_diff (sub hz).1)).differentiableWithinAt
    · intro z hz
      obtain ⟨i,w⟩ := r (upperPoint z) (sub hz).2
      have d := (hol i).differentiableAt (o.mem_nhds (show upperPoint z ∈ U from (sub hz).2))
      exact ⟨i, (d.hasDerivAt.comp z (upper_diff (sub hz).1).hasDerivAt).deriv.symm ▸
        mul_ne_zero w (upper_ne (sub hz).1)⟩

#print axioms UpperImmersion.pull
end
end Klein.Stability.Tiles.Triangulation
