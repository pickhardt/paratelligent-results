import MBRayleigh
import MBHolomorphic

/-! # From one reference calculus to every harmonic chart

The harmonic generators, centered disk atlas, scalar test domain
and smooth vector sections all live on the reference surface.
Only uniformization and the scalar Rayleigh principle involve the
deformed surface. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


namespace Harmonic
variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {c : Calculus H} {g : ℝ} {p : Physical μ ν c g}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Fields p}
  {P : Harmonic E F}


structure Family (P : Harmonic E F) (eigen : E → ℝ) where
  atlas : Atlas P
  tests : Tests S
  vectors : SmoothSections tests F.e g
  uniformizer : ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 → Uniformizer (atlas.differential h)
  rayleigh : ∀ h l r, (uniformizer h l r).Rayleigh tests (eigen h)

namespace Family
variable {eigen : E → ℝ} (u : P.Family eigen)

include u in
theorem small (h : E) (r : ‖h‖ ≤ 0.065) (x : S) : ‖P.coeff h x‖ < 1 := by
  let d := u.atlas.differential h
  have k := d.centered (P.continuous h) (P.mass u.atlas.orthogonal h) x
  exact lt_of_le_of_lt (k.bound (norm_nonneg h)) (by linarith only [r])

def chart (h : E) (l : 0 < ‖h‖) (r : ‖h‖ ≤ 0.065) : P.Chart h (eigen h) :=
  let metric := u.uniformizer h l r
  let frame := metric.frame (P.continuous h) (u.small h r) p.model.surface.area
    (P.mass u.atlas.orthogonal h) (u.rayleigh h l r)
  ⟨frame,u.vectors.green frame p.model.s (fun _ => Iff.rfl) rfl,rfl⟩

#print axioms chart
end Family
end Harmonic
end
end Klein.Stability.ComplexTest
