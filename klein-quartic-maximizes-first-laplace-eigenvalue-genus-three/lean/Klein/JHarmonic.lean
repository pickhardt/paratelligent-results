import JVariation

/-! # One tangent chart for all small deformations -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S B : Type} [TopologicalSpace S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
  {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure B} [IsFiniteMeasure ν]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {g t eig : ℝ}

open ComplexColumn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : Physical μ ν c g}

structure Harmonic (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Fields p) where
  coord : E ≃ₗ[ℝ] Parts
  metric : ∀ h, ‖h‖^2 = Symmetry.dot (coord h).1 (coord h).1 + Symmetry.dot (coord h).2 (coord h).2
  plus : SixFields F p.calibration.matrix.F.base
  minus : SixFields F p.calibration.matrix.M.base

namespace Harmonic
variable {F : Fields p} (P : Harmonic E F)
def coeff (h : E) (x : S) := synth P.plus.v (P.coord h).1 x + synth P.minus.v (P.coord h).2 x

structure Chart (h : E) (eig : ℝ) where
  frame : CoFrame μ ‖h‖ eig
  green : F.e.Green frame p.model.s
  field : frame.m = P.coeff h

variable {P} {h : E} (a : P.Chart h eig)

theorem variation : (a.green.tensor p.model.f).Rows
    (p.calibration.symmetry.L (p.calibration.frame.put (P.coord h))) := by
  have u := p.model.s.first (c.u p.model.f)
  have reg := a.green.continuous _ (a.green.elliptic _ u.1 u.2)
  intro i j
  obtain ⟨hf,f⟩ := P.plus.mix_eq reg.1 reg.2 (P.coord h).1 i j
  obtain ⟨hg,g'⟩ := P.minus.mix_eq reg.1 reg.2 (P.coord h).2 i j
  change p.calibration.matrix.combine (p.calibration.frame.get
    (p.calibration.frame.put (P.coord h))) i.val j.val =
    ∫ x, refEntry F x i j (a.frame.m x) ∂μ
  rw [p.calibration.frame.read,Datum.apply,Pi.add_apply,Pi.add_apply,f,g',
    ←integral_add hf hg,a.field]
  simp only [coeff,map_add]

def Chart.deformation : Deformation p F ‖h‖ eig where
  frame := a.frame
  green := a.green
  v := p.calibration.frame.put (P.coord h)
  tangent := ⟨P.coord h,rfl⟩
  size := by
    have e := p.calibration.frame.norm (P.coord h)
    rw [← P.metric] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  variation := variation a

#print axioms Chart.deformation
end Harmonic

end
end Klein.Stability.ComplexTest
