import RealDeRham
import RealLine
import GeoIntegrability

/-! Smooth maps and conformal structures on the compactified curves.
The source coordinate uses the positive unit frame. The target uses
ordinary x away from its six exceptional points. Smoothness is imposed
on the whole curve in both charts. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
open scoped ComplexConjugate ContDiff Topology
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def SmoothMap (q : Quintic) (f : Quintic.base.Curve ≃ₜ q.Curve) : Prop :=
  ∀ g : CurveGerm, ∃ r : Bool, ∃ u v : ℂ → ℂ,
    ContDiffAt ℝ ∞ u g.t ∧ ContDiffAt ℝ ∞ v g.t ∧
    ∀ᶠ z in 𝓝 g.t, (v z ^ 2 = if r then q.rev (u z) else q.f (u z)) ∧
      f (Quintic.basePoint.symm (g.point z)) =
        if r then q.inf (u z,v z) else q.aff (u z,v z)

def Quintic.xCoord (q : Quintic) : q.Curve → ℂ
  | none => 0
  | some p => p.val.1

def push (ρ : Point → ℝ) (q : Quintic) (f : Quintic.base.Curve ≃ₜ q.Curve)
    (p : Point) (v : ℂ) : ℂ :=
  fderiv ℝ (fun z => q.xCoord (f (Quintic.basePoint.symm (LocalX.chart p z))))
    (abscissa p) (v / (Real.sqrt (ρ p) : ℂ))

def Conformal (ρ : Point → ℝ) (a c : Point → ℂ) (q : Quintic)
    (f : Quintic.base.Curve ≃ₜ q.Curve) : Prop :=
  ∀ᵐ p ∂SheetArea.measure ρ, ∀ v,
    push ρ q f p (endomorphism a c p v) = Complex.I * push ρ q f p v

/-- Smooth integrability in dimension two and the hyperelliptic
description of a compact surface of genus two. No period or
localization assertion occurs in this formulation. -/
def Uniformization (ρ : Point → ℝ) (h : IntegralHomology) : Prop :=
  ∀ a ∈ (Probe.canonical ρ).scalar, ∀ c ∈ (Probe.canonical ρ).tensor,
    (∀ x v, endomorphism a c x (endomorphism a c x v) = -v) →
    (∀ x v, v ≠ 0 → 0 < (conj v * endomorphism a c x v).im) →
    ∃ q : Quintic, ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
      Positive h q f ∧ SmoothMap q f ∧ Conformal ρ a c q f

/-- Naturality of de Rham integration for any smooth homeomorphism
and any regular differential on any monic quintic. No complex
linearity or period-plane matching is required of the map. -/
def DeRhamPullback (ρ : Point → ℝ) (s : PeriodLaws) : Prop :=
  ∀ q : Quintic, ∀ f : Quintic.base.Curve ≃ₜ q.Curve, SmoothMap q f →
    ∀ g : ℂ → ℂ, q.FirstKind g → ∃ α : TangentForm, LocallyExact ρ α ∧
      (∀ᵐ p ∂SheetArea.measure ρ, ∃ k : ℂ, ∀ v, α p v = k * push ρ q f p v) ∧
      ∀ l : Cycle, line ρ l α =
        ∑ j, (s.hom.read q (f ∘ Quintic.base.loop l.x l.y) j : ℂ) * (s.paths q).period g j

theorem Conformal.differential {ρ : Point → ℝ} {a c : Point → ℂ} {q : Quintic}
    {f : Quintic.base.Curve ≃ₜ q.Curve} {α : TangentForm} (e : Conformal ρ a c q f)
    (k : ∀ᵐ p ∂SheetArea.measure ρ, ∃ k : ℂ, ∀ v, α p v = k * push ρ q f p v) :
    ComplexLinearFor ρ a c α := by
  filter_upwards [e,k] with p he hk
  obtain ⟨t,ht⟩ := hk
  intro v
  rw [ht,ht,he,mul_left_comm]

#print axioms Conformal.differential
end
end Bolza.Geo
