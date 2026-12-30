import RealResidues
import RealDensity
import RealMarking

/-! Actual first-kind differentials on the central quintic. The Hilbert
space representative is constructed from the affine coefficient. At
exceptional points only the L² class of this representative matters. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts
open scoped InnerProductSpace Topology
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def FirstForm (f : Diff) : Prop :=
  Regular f ∧ ∃ P Q, InfinityChart.LocalParameter P Q ∧
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] InfinityChart.differential P f

theorem firstForm {f : Diff} (e : Holomorphic f) : FirstForm f := by
  obtain ⟨u,a,h⟩ := e
  exact ⟨u,_,_,InfinityChart.chart.localParameter,(InfinityChart.chart.series a).first h⟩

def coefficient (ρ : Point → ℝ) (f : Diff) (x : Point) :=
  f (abscissa x) (ordinate x) / Real.sqrt (ρ x)

abbrev Forms (ρ : Point → ℝ) := RealL2.U (SheetArea.measure ρ)

def asForm (ρ : Point → ℝ) (f : Diff) : Forms ρ := by
  classical
  exact if a : MemLp (coefficient ρ f) 2 (SheetArea.measure ρ) then a.toLp _ else 0

/-- The ordinary de Rham and Riemann theorems in a common symplectic
basis. The two-sheet change of variables will be proved separately. -/
structure FirstRelations (ρ : Point → ℝ) (h : HodgeTheory) (b : SinglePole h.hom) : Prop where
  finite : ∀ f, FirstForm f → MemLp (coefficient ρ f) 2 (SheetArea.measure ρ)
  hol : ∀ f, FirstForm f → rawPeriods b.basis f ∈ (h.fiber Quintic.base.moduli).hol
  wedge : ∀ f g, FirstForm f → FirstForm g →
    Geo.cross (rawPeriods b.basis f) (bar (rawPeriods b.basis g)) =
      -2 * Complex.I * ⟪asForm ρ g,asForm ρ f⟫_ℂ

namespace FirstRelations
variable {ρ : Point → ℝ} {h : HodgeTheory} {b : SinglePole h.hom}
    (k : FirstRelations ρ h b) (d : Density ρ)

include k in
theorem value (f : Diff) (e : Holomorphic f) :
    ∀ᵐ x ∂SheetArea.measure ρ, asForm ρ f x =
      f (abscissa x) (ordinate x) / Real.sqrt (ρ x) := by
  have a := k.finite f (firstForm e)
  rw [asForm,dif_pos a]
  exact a.coeFn_toLp

def family : Family Moduli where
  fiber := h.fiber
  base := Quintic.base.moduli
  γ := b.meromorphic.data.cycles
  meromorphic := b.meromorphic.data.data
  regular f e := k.hol f (firstForm e)
  riemann f g hf hg := by
    have eq := k.wedge f g (firstForm hf) (firstForm hg)
    rw [d.sheets.pair _ k.value f g hf hg] at eq
    exact eq

def canonical : b.meromorphic.data.reference.Canonical := (k.family d).canonical

def curve (eh : ClassicalEhresmann) (a : Parameters) :=
  h.curve b.meromorphic (k.canonical d) eh a

def fibration (eh : ClassicalEhresmann) (a : Parameters) :
    Fibration (k.family d).atlas (k.curve d eh a) a (k.family d).ref :=
  h.fibration b.meromorphic (k.canonical d) eh a

#print axioms family
#print axioms fibration
end FirstRelations
end
end Bolza.Geo
