import FDrop
import FHRecover
import FTLocal

/-! # Locating one high competitor
The center-fibre argument only tests a nonzero deformation if its value
is at least the reference value. The spectral data on a competitor are
used only in the trace case. -/
namespace Klein.Hexagonal.Comparison
open Stability MetricComparison CellComparison KleinMap
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 56000
variable {E Y K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace Y] [MetricSpace K]
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner

structure Family (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  chart : Chart E
  source : Data E (objective basepoint)
  matchMetric : ∀ h, 0 < ‖h‖ → ∀ r : ‖h‖ ≤ 0.065, G ≤ first (Glued (chart.P h)) →
      Stretch.Matched source h (chart.P h) r

abbrev Family.center (a : Family E) := a.source.use.base.marked.physical.center

theorem Family.above (a : Family E) : G < first (Glued reference) := by
  change G < objective basepoint
  unfold G
  linarith only [a.center.tight.1]

def Within (P : E → Marking) (Y : Type) [MetricSpace Y] :=
  ∃ h : E, ‖h‖ ≤ 0.065 ∧ Nonempty (Glued (P h) ≃ᵢ Y)

def Traced (u : Chart E) (Y : Type) [MetricSpace Y] :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p) (d : CellComparison.ShortData u.atlas objective (forget p)),
    Tubes.BoundaryBounds Y (d.l 0)

def Unsigned (Y : Type) [MetricSpace Y] :=
  ∃ (p : Marking) (_ : Y ≃ᵢ Glued p) (ℓ : ℝ), FootData p ∧
    SystolicBound Y ℓ ∧ Tubes.BoundaryBounds Y ℓ

theorem threshold {v : ℝ} (h : G ≤ v) : 2.677930 ≤ v := by
  unfold G at h
  linarith only [h]

variable (a : Family E)
theorem locate (d : Traced a.chart Y) (high : G ≤ first Y) : Within a.chart.P Y := by
  obtain ⟨p,e,t,bnd⟩ := d
  letI : CompactSpace Y := e.symm.toHomeomorph.compactSpace
  have sys := Tubes.metric_systole bnd (threshold high)
  have hi : G ≤ objective (forget p) := high.trans_eq (first_eq e)
  obtain ⟨all,sorted,last,b,same⟩ := t.recover a.chart.mirrorLaw sys hi
  obtain ⟨h,hit,r⟩ := b.localize_free (eig := objective) all sorted last (by
    intro z pos small accept
    rw [same z small] at accept
    change first (Glued reference) ≤ first (Glued (a.chart.P z)) at accept
    have drop := local_drop pos (a.matchMetric z pos small (a.above.le.trans accept))
    linarith only [accept,drop.2,pos])
  obtain ⟨i⟩ := (isometric (a.chart.P h) p).mp ((same h r).symm.trans hit)
  exact ⟨h,r,⟨i.trans e.symm⟩⟩

omit [NormedSpace ℝ E] in
theorem unsigned (P : E → Marking) (zero : P 0 = reference) (d : Unsigned Y)
    (high : G ≤ first Y) : Within P Y := by
  obtain ⟨p,e,ℓ,foot,sys,b⟩ := d
  obtain ⟨i⟩ := Tubes.high_exact b sys (threshold high) e foot
  exact ⟨0,by norm_num,by rw [zero]; exact ⟨i.symm⟩⟩

#print axioms locate
#print axioms unsigned
end
end Klein.Hexagonal.Comparison
