import PPeCore
import PLaUnique

/-! Recover the single-pole formula in an arbitrary analytic parameter
from the genuine-pole case and the first-kind alternating relation. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge Filter Topology InfinityChart
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

theorem PoleResidue.full {c : IntegralHomology} (r : PoleResidue c) (h : PeriodPairing c) :
    ∀ P Q, LocalParameter P Q →
    ∀ f g : Diff, Regular f → Regular g →
    ∀ (a : Series P f) (b : Series P g),
      (∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f) →
      ∀ z w, HasPeriods c f z → HasPeriods c g w →
        Bilinear.cross z w = 2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b := by
  intro P Q hp f g hf hg a b ext z w hz hw
  exact r.extend h hp hf hg a b (a.no_neg ext) hz hw

theorem PoleLaws.pole_residue {c : IntegralHomology} (k : PoleLaws c) :
    PoleResidue c := by
  intro P Q hp f g hf hg a b ha _
  exact k.residue P Q hp f g hf hg a b (a.first ha)

/-- A genuine pole is equivalent to nonexistence of an analytic extension.
The Laurent residue is already zero by definition of Series. -/
theorem InfinityChart.Series.genuine_iff {P : ℂ → ℂ × ℂ} {g : Diff} (b : Series P g) :
    (∃ k < -1, b.coeff k ≠ 0) ↔
      ¬ ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P g := by
  constructor
  · rintro ⟨k,hk,nonzero⟩ ext
    exact nonzero (b.no_neg ext k (by omega))
  intro ne
  by_contra no
  exact ne (b.first (b.pole_free no))

#print axioms PoleResidue.full
#print axioms PoleLaws.pole_residue
#print axioms InfinityChart.Series.genuine_iff
end
end Bolza.Geo
