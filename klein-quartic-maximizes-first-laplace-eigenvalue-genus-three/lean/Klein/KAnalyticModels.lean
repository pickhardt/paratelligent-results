import KAnalyticSlices
import KAnalyticQuadrature

/-! Assemble the two analytic error theorems from explicit mode sums.
Only finite coefficient identities are requested by the constructors.
The estimates on the whole complex disk and all omitted coefficients
are consequences of the preceding bounds. -/
namespace Klein.Column
noncomputable section

/-- A coordinate of the reflected column on one edge. The two arrays
include the mode amplitudes and phases. They can also be conjugated
together with the change of slice for a conjugate coordinate. -/
structure EdgeTrace where
  path : Slice
  a : ℕ → ℂ
  b : ℕ → ℂ
  ha : ∀ i < 79, ‖a i‖ ≤ magnitude i
  hb : ∀ i < 79, ‖b i‖ ≤ magnitude i

namespace EdgeTrace

def ofPhases (path : Slice) (v w : ℕ → ℂ)
    (hv : ∀ i < 79, ‖v i‖ ≤ 1) (hw : ∀ i < 79, ‖w i‖ ≤ 1) : EdgeTrace where
  path := path
  a := fun i => exactAmplitude i * v i
  b := fun i => exactAmplitude i * w i
  ha := fun i hi => phased_norm i (hv i hi)
  hb := fun i hi => phased_norm i (hw i hi)

def field (u : EdgeTrace) (d : Bool) := u.path.component d u.a u.b

theorem analytic (u : EdgeTrace) (d : Bool) :
    EdgeAnalytic (u.field d) (10^10) :=
  u.path.component_bound d u.ha u.hb
end EdgeTrace

structure JumpFields where
  source : EdgeTrace
  reflected : EdgeTrace
  phase : ℂ
  phaseBound : ‖phase‖ ≤ 1

def JumpFields.value (a : JumpFields) (normal : Bool) (y : ℂ) : ℂ :=
  a.source.field normal y + a.phase * a.reflected.field normal y

def JumpModel.fromFields {jumpCoeff : Bool → ℕ → ℕ → ℂ} (a : Bool → ℕ → JumpFields)
    (hc : ∀ b i, i < 8 → ∀ k < 120, diskCoeff ((a b i).value b) k = jumpCoeff b i k) :
    JumpModel jumpCoeff where
  F := fun b i => (a b i).value b
  analytic := fun b i _ => jump_envelope ((a b i).source.analytic b)
    ((a b i).reflected.analytic b) (a b i).phaseBound
  coeff := hc

/-- One entry of the transported stress tensor. The speed may include a
sign or unit phase for the transport. -/
structure StressFields where
  tangent : EdgeTrace
  normal : EdgeTrace
  tangentBar : EdgeTrace
  normalBar : EdgeTrace
  speed : ℂ
  speedBound : ‖speed‖ ≤ 1

def StressFields.value (a : StressFields) (y : ℂ) : ℂ :=
  (a.speed/2) * (1 - a.tangent.path.z y * a.tangent.path.w y) *
    (a.tangent.field true y * a.normalBar.field true y +
      a.normal.field true y * a.tangentBar.field true y)

theorem StressFields.analytic (a : StressFields) : EdgeAnalytic a.value (10^21) :=
  matrix_envelope (a.tangent.analytic true) (a.normalBar.analytic true)
    (a.normal.analytic true) (a.tangentBar.analytic true)
    (a.tangent.path.factor_bound a.speedBound)

def ClassModel.fromFields {matrix : Bool → CMat} (a : ℕ → ℕ → ℕ → ℕ → StressFields)
    (hc : ∀ p i, i < 8 → ∀ j < 8,
      matrix p i j = classSum p (fun b g => quadrature (a i j b g).value)) :
    ClassModel matrix where
  entry := fun i j b g => (a i j b g).value
  analytic := fun i _ j _ b _ g _ => (a i j b g).analytic
  coeff := hc

#print axioms JumpModel.fromFields
#print axioms ClassModel.fromFields
end
end Klein.Column
