import YStrip
import YQuadratic

/-! # The quadratic differential on the cyclic cover
Its multiplier cancels the squared derivative of the covering map.
In the convention of Axial.harmonic the shear reads the real part. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

variable (u : UpperUniformization)

def stripDifferential : (Fin 6 → ℂ) →ₗ[ℝ] (ℂ → ℂ) where
  toFun c z := -4 * Complex.I * _root_.deriv cover z ^ 2 * quadratic u c (cover z)
  map_add' a b := by
    ext z : 1
    simp only [Pi.add_apply,quadratic_add,mul_add]
  map_smul' r a := by
    ext z : 1
    simp only [Pi.smul_apply,RingHom.id_apply,quadratic_smul,mul_smul_comm]

theorem pull_period (c : Fin 6 → ℂ) {z : ℂ} (h : z ∈ StripField.strip) :
    stripDifferential u c (z + mark 18) = stripDifferential u c z := by
  obtain ⟨k,hk,v,d⟩ := cover_wrap h
  simp only [stripDifferential,LinearMap.coe_mk,AddHom.coe_mk,v,d]
  rw [← quadratic_deck u c hk (cover_in h)]
  ring

theorem pull_holo (c : Fin 6 → ℂ) :
    DifferentiableOn ℂ (stripDifferential u c) StripField.strip := by
  have h : DifferentiableOn ℂ cover StripField.strip :=
    fun _ hz => (cover_diff hz).differentiableWithinAt
  exact (((h.deriv StripField.opened).pow 2).const_mul (-4 * Complex.I)).mul
    ((quadratic_hol u c).comp h (fun _ hz => mem_ball_zero_iff.mpr (cover_in hz)))

#print axioms pull_holo
#print axioms pull_period
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
