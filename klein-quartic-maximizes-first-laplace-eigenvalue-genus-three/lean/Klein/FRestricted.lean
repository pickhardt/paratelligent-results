import FBoundary
import EStability
import EObjective

/-! # Spectral rigidity for an unsigned cut -/
namespace Klein.Hexagonal.Tubes
open Set Real KleinMap
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {Y : Type} [MetricSpace Y] {p : Marking} {ε ℓ : ℝ}

theorem high_twists
    (c : BoundaryBounds Y ℓ) (sys : SystolicBound Y ℓ) (high : 2.677930 ≤ first Y)
    (e : Y ≃ᵢ Glued p) (h : NearFoot p ε) (tol : ε ≤ 0.00644) : NearCoherent p ε := by
  letI : CompactSpace Y := e.symm.toHomeomorph.compactSpace
  exact stable h e sys (by linarith only [metric_systole c high,tol])

theorem high_exact
    (c : BoundaryBounds Y ℓ) (sys : SystolicBound Y ℓ) (high : 2.677930 ≤ first Y)
    (e : Y ≃ᵢ Glued p) (h : FootData p) : Nonempty (Y ≃ᵢ Glued reference) := by
  letI : CompactSpace Y := e.symm.toHomeomorph.compactSpace
  exact identify h e sys (by linarith only [metric_systole c high])

theorem high_alternative
    (c : BoundaryBounds Y ℓ) (sys : SystolicBound Y ℓ)
    (e : Y ≃ᵢ Glued p) (h : FootData p) :
    first Y < 2.677930 ∨ Nonempty (Y ≃ᵢ Glued reference) := by
  rcases lt_or_ge (first Y) 2.677930 with low | high
  · exact .inl low
  · exact .inr (high_exact c sys high e h)

/-- A restricted comparison. Only a scalar lower estimate is needed at
the named surface. The volume and systole hypotheses concern Y. -/
theorem restricted_maximum {K : Type} [MetricSpace K]

    (c : BoundaryBounds Y ℓ) (sys : SystolicBound Y ℓ)
    (e : Y ≃ᵢ Glued p) (h : FootData p) (k : KleinPresentation K)
    (lower : 2.677930 ≤ first K) :
    first Y ≤ first K ∧ (first Y = first K ↔ Nonempty (Y ≃ᵢ K)) := by
  rcases high_alternative c sys e h with low | iso
  · have l := low.trans_le lower
    exact ⟨l.le,fun q => (l.ne q).elim,fun ⟨i⟩ => first_eq i⟩
  · obtain ⟨i⟩ := iso
    obtain ⟨j⟩ := k.isometry
    let f := i.trans j.symm
    exact ⟨(first_eq f).le,fun _ => ⟨f⟩,fun _ => first_eq f⟩

#print axioms restricted_maximum
#print axioms high_twists
#print axioms high_alternative
end
end Klein.Hexagonal.Tubes
