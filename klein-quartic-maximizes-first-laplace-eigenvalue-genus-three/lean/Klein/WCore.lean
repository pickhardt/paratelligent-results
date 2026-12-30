import WHilbert
import WSmooth

/-! # The closed graph of the broken Sobolev jet

The bulk and trace components are stored as real L² classes. We
take the closed linear span of smooth chamber fields with all their
derivative and trace data, including both tangential derivatives. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

abbrev Bulk := RealL2 μ
abbrev EdgeL := RealL2 ν
abbrev Raw := Bulk × (Bool → Bulk) × (Bool → Bool → Bulk) ×
  (Bool → Bool → EdgeL) × (Bool → EdgeL)

def tangential (f : ℂ → ℝ) (s : Wall) (y : ℝ) :=
  factor (pt s y) * _root_.deriv (fun t => f (along (pt s y) (-Complex.I * dir s y) t)) 0

def bankFace (p : Sides) (b : Bool) : Face :=
  if b then reflect false (segments.wall p) (segments.face p) else segments.face p

structure HasJet (P : RealField) (w : Raw) : Prop where
  value : ∀ᵐ x ∂μ, w.1 x = P x.1 x.2.val
  first : ∀ b : Bool, ∀ᵐ x ∂μ, w.2.1 b x = rgradient (P x.1) x.2.val b
  second : ∀ i j : Bool, ∀ᵐ x ∂μ, w.2.2.1 i j x = rhessianAt (P x.1) x.2.val i j
  left : ∀ b : Bool, ∀ᵐ p ∂ν, w.2.2.2.1 false b p =
    rtraceAt (P (segments.face p)) (segments.wall p) b (segments.y p)
  right : ∀ b : Bool, ∀ᵐ p ∂ν, w.2.2.2.1 true b p =
    reverse b (rtraceAt (P (reflect false (segments.wall p) (segments.face p)))
      (segments.wall p) b (segments.y p))
  tangent : ∀ b : Bool, ∀ᵐ p ∂ν, w.2.2.2.2 b p =
    tangential (P (bankFace p b)) (segments.wall p) (segments.y p)

def D : Submodule ℝ Raw :=
  (Submodule.span ℝ {w | ∃ P : RealField,
    (∀ i, ContDiff ℝ 2 (P i)) ∧ HasJet P w}).topologicalClosure

#print axioms D
end
end Klein.Stability.Tiles.Triangulation.Standard

