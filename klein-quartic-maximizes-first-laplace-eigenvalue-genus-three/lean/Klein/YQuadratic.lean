import KleinTensors

/-! # Quadratic differentials in the universal disk
The canonical lift fixed by adjunction is a column of holomorphic
one-forms. Every quadratic polynomial in this column has weight two
under deck transformations. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

variable (u : UpperUniformization)

def quadratic (c : Fin 6 → ℂ) (z : ℂ) : ℂ :=
  ∑ j, c j * productAt (u.data.edge.disk.F z) j

theorem quadratic_add (a b : Fin 6 → ℂ) (z : ℂ) :
    quadratic u (a+b) z = quadratic u a z + quadratic u b z := by
  simp only [quadratic,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem quadratic_smul (r : ℝ) (a : Fin 6 → ℂ) (z : ℂ) :
    quadratic u (r • a) z = r • quadratic u a z := by
  simp only [quadratic,Pi.smul_apply,Complex.real_smul,Finset.mul_sum,mul_assoc]

theorem quadratic_hol (c : Fin 6 → ℂ) :
    DifferentiableOn ℂ (quadratic u c) (ball 0 1) := by
  apply DifferentiableOn.sum
  intro j _
  exact ((u.data.edge.disk.hol (mono j).1).mul
    (u.data.edge.disk.hol (mono j).2)).const_mul _

theorem quadratic_deck (c : Fin 6 → ℂ) {k : Motion} (hk : k ∈ gamma)
    {z : ℂ} (hz : ‖z‖ < 1) :
    _root_.deriv k.atZ z ^ 2 * quadratic u c (k.atZ z) = quadratic u c z := by
  have e := u.differentials hk hz
  rw [quadratic,quadratic,←e,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [product_smul,mul_left_comm]

theorem canonical_disk {z : ℂ} (hz : ‖z‖ < 1) :
    canonical (u.data.edge.disk.F z) (Symmetry.Canonical.velocity u.data.edge.disk.F z) = u.data.edge.disk.F z :=
  u.data.disk.fixed hz

theorem quadratic_invariant (c : Fin 6 → ℂ) {z w : ℂ}
    (hz : ‖z‖ < 1) (h : Related gamma z w) :
    (1-‖z‖^2)^2 * ‖quadratic u c z‖ = (1-‖w‖^2)^2 * ‖quadratic u c w‖ := by
  obtain ⟨k,hk,rfl⟩ := h
  have e := congrArg norm (quadratic_deck u c hk hz)
  have d : ‖_root_.deriv k.atZ z‖ = k.scaleAt z := by
    rw [(k.jac hz).deriv,Motion.scaleAt,norm_div,norm_mul,norm_pow,k.unit,one_mul,
      ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos k.gap]
  rw [norm_mul,norm_pow,d] at e
  rw [←e,k.boundaryScale hz]
  ring

#print axioms quadratic_deck
#print axioms quadratic_invariant
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
