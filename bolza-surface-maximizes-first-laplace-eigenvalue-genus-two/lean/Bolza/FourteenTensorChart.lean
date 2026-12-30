import FourteenTensor
import FourteenTensorBombieri
import FourteenBracketBase

/-! Pass from homogeneous bracket equations and explicit Bombieri
norms to the two chart estimates. Here the middle coefficient is
fixed to the one computed from the quintic and accessory quadratic. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 7500

variable {p : Quintic} {r v : ℝ}

/-- Homogeneous forms in the orthonormal chart and their basis change.
The variables u and w on the right are monic form values. -/
structure BracketForms (p : Quintic) (r v : ℝ) where
  C : Change
  R₃ : Bin₂
  R₅ : Bin₄
  r_nonneg : 0 ≤ r
  v_nonneg : 0 ≤ v
  norm₃ : R₃.sq = r^2
  norm₅ : R₅.sq = v^2
  third : ∀ z : Pair ℂ, R₃.poly (z false) (z true) =
    let u := monic C z false
    let w := monic C z true
    (-40) * (p.σ*w^2 + p.τ*u*w + p.υ*u^2)
  fifth : ∀ z : Pair ℂ, R₅.poly (z false) (z true) =
    let u := monic C z false
    let w := monic C z true
    p.n4*w^4 + p.n3*u*w^3 + p.n2*u^2*w^2 + p.n1*u^3*w + p.n0*u^4

def Data.of_brackets (b : BracketForms p r v) : Data p r v where
  C := b.C
  n₂ := p.n2
  r_nonneg := b.r_nonneg
  v_nonneg := b.v_nonneg
  norm₃ := (third_orthonormal p b.C b.R₃ b.third).trans b.norm₃
  norm₅ := (fifth_orthonormal p p.n2 b.C b.R₅ b.fifth).trans b.norm₅

theorem BracketForms.column (b : BracketForms p r v) {h : ℝ} (hh : 0 ≤ h)
    (e : ∀ x : Pair ℂ, ∀ i, ‖x i‖^2 ≤ h * mass (b.C x)) : Evaluation p r v h 2 4 :=
  (Data.of_brackets b).column hh e

theorem BracketForms.operator (b : BracketForms p r v)
    (e : ∀ x, 1.35 * mass x ≤ mass (b.C x)) :
    Evaluation p r v (1/1.35) 1.414214 2 ∧
      ‖p.n4‖^2 + ‖p.n0‖^2 ≤ (v*(1/1.35)^2)^2 :=
  (Data.of_brackets b).operator e

#print axioms Data.of_brackets
#print axioms BracketForms.column
#print axioms BracketForms.operator
end
end Bolza.ChartTensor
