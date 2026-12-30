import JMFermi
import JMRead
import JTrace

/-! # Identifying the two class matrices

The two banks share their restriction for a smooth eigenfunction.
For the discontinuous finite column the two traces are instead
transported separately by the monomial action of their tiles. The
infinitesimal twist is read as a volume shear on each collar. -/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

open MeasureTheory
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : ℝ} {c : Calculus H}

open Gallery

structure Marked (model : Model μ ν c g) where
  traces : TraceBanks c
  calibration : Calibration H
  bankMeasure : Measure B
  finite : IsFiniteMeasure bankMeasure
  lengths : Fin 36 → ℝ
  arclength : bankMeasure.real Set.univ = ∑ k, lengths k
  edge : ∀ k, lengths k ≤ 1
  coord : B → ℂ
  radius : ∀ᵐ y ∂bankMeasure, ‖coord y‖ ≤ 0.301
  integrable : Integrable (fun y => Tiles.gradient (coord y)) bankMeasure
  norm : ‖traces.restriction model.f‖^2 = ∫ y, Tiles.gradient (coord y) ∂bankMeasure
  read : H → Readout
  integrate : ∀ w, ∀ i < 8, ∀ j < 8, traces.mirror.matrix w i j =
    ∑ b ∈ range 36, contribution (read w) i j b
  finiteColumn : Transport (read model.f)
  common : ∀ w, c.global w → c.lap w = g • c.u w →
    ∀ b ∈ range 36, ∀ d ∈ range 36, opposite b d →
    ∀ n, ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1, read w b n i y = read w d n i y
  components : ℕ
  pieces : Fin components → Finset ℕ
  split : ∀ f : ℕ → ℂ, (∑ k, ∑ b ∈ pieces k, f b) = ∑ b ∈ bank, f b
  collar : Fin components → Collar g
  restriction : ∀ k, ℕ → Solution (collar k)
  period : ∀ i < 8, ∀ j < 8, ∀ k, ((restriction k i).flow (restriction k j).dual).period 0 =
    ∑ b ∈ pieces k, contribution (read (model.s.Y model.f)) i j b
  variation : ∀ i < 8, ∀ j < 8, calibration.symmetry.L calibration.symmetry.twist.vector i j =
    ∑ k, ((restriction k i).flow (restriction k j).dual).shear

namespace Marked
variable {model : Model μ ν c g} (a : Marked model)

theorem equal_banks (i j : ℕ) (hi : i < 8) (hj : j < 8) (b : ℕ) (hb : b ∈ range 36)
    (d : ℕ) (hd : d ∈ range 36) (e : opposite b d) :
    contribution (a.read (model.s.Y model.f)) i j b =
    contribution (a.read (model.s.Y model.f)) i j d := by
  let w := model.s.Y model.f
  have p := model.s.first (c.u model.f)
  have h := a.common w p.1 p.2 b hb d hd e
  unfold contribution
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro y hy
  change sideValue (a.read w) i j b y = sideValue (a.read w) i j d y
  rw [sideValue,sideValue,h _ i hi y hy,h _ j hj y hy,h _ i hi y hy,h _ j hj y hy,e.1]

theorem identity (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    a.traces.mirror.matrix (model.s.Y model.f) i j =
      2 * a.calibration.symmetry.L a.calibration.symmetry.twist.vector i j := by
  rw [a.integrate _ i hi j hj,Gallery.pair _ (a.equal_banks i j hi hj),
    a.variation i hi j hj,← a.split]
  congr 1
  exact sum_congr rfl (fun k _ => ((a.restriction k i).boundary (a.restriction k j).dual
    |>.trans (a.period i hi j hj k)).symm)

theorem length : a.bankMeasure.real Set.univ ≤ 36 := by
  rw [a.arclength]
  exact (sum_le_sum (s:=univ) fun i _ => a.edge i).trans (by norm_num)

def derivative : Density a.bankMeasure (Column.normBudget 1) ‖a.traces.mirror.restrict model.f‖ where
  value y := Tiles.gradient (a.coord y)
  integrable := a.integrable
  norm := a.norm
  pointwise := a.radius.mono fun _ hy => Tiles.gradient_bound hy

def physical : Physical μ ν c g where
  model := model
  mirrors := a.traces.mirror
  calibration := a.calibration
  bankMeasure := a.bankMeasure
  finite := a.finite
  length := a.length
  derivative := a.derivative
  analytic i hi j hj := (a.integrate _ i hi j hj).trans (a.finiteColumn.integral i j hi hj)
  stress := a.identity

#print axioms identity
#print axioms physical
end Marked
end
end Klein.Stability
