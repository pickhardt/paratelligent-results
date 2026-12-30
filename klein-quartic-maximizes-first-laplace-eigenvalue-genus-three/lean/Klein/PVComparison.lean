import PVBase
import FLength
import FMain

/-! # Genus-three comparison for the classical quotient
Local data are needed only on the high part of the punctured ball.
Only competitors reaching the indicated spectral window need words.
-/
namespace Klein.Hexagonal.Poisson
open Stability MetricComparison CellComparison KleinMap
open Stability.Tiles.Triangulation.Standard.MirrorCut
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 56000
variable {K Y : Type} [MetricSpace K] [MetricSpace Y] [CompactSpace K] [CompactSpace Y]
variable {a : Surface K} {d : Surface Y}

namespace Quartic
variable (q : Quartic a)

def Realized : Prop :=
  ∀ h, 0 < ‖h‖ → ∀ r : ‖h‖ ≤ 0.065, G ≤ first (Glued (q.coordinates.P h)) →
    Comparison.Realization q.source h (q.coordinates.P h) r

def family (localLaw : q.Realized) : Comparison.Family Parameter :=
  Comparison.ofLength q.chart q.source localLaw

omit [CompactSpace Y] in
theorem words (w : WordsAt q.chart Y) : Comparison.Traced q.chart Y := by
  obtain ⟨p,e,m,⟨b⟩⟩ := w
  exact ⟨p,e,m.short,b.bounds⟩

theorem maximum (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → WordsAt q.chart Y) :
    d.eigenvalue ≤ a.eigenvalue ∧ (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ K)) := by
  rw [d.equality, a.equality]
  apply Comparison.maximum (q.family localLaw) q.presentation
  intro high
  exact .inl (q.words (w (high.trans_eq d.equality.symm)))

theorem near (localLaw : q.Realized) (d : Surface Y)
    (w : WordsAt q.chart Y) {ε : ℝ}
    (small : ε ≤ 0.00000000004785) (gap : a.eigenvalue - d.eigenvalue ≤ ε) :
    ∃ h : Parameter, Nonempty (Glued (q.coordinates.P h) ≃ᵢ Y) ∧ ‖h‖ < 0.00000000182 ∧
      ‖h‖ ≤ ε / 0.02633 := by
  rw [a.equality, d.equality] at gap
  exact Comparison.near (q.family localLaw) q.presentation
    (fun _ => .inl (q.words w)) small gap

theorem quantitative (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → WordsAt q.chart Y) {r : ℝ}
    (outside : ∀ h : Parameter, Nonempty (Glued (q.coordinates.P h) ≃ᵢ Y) → r ≤ ‖h‖) :
    min 0.00000000004785 (0.02633*r) ≤ a.eigenvalue - d.eigenvalue := by
  rw [a.equality, d.equality]
  exact Comparison.quantitative (q.family localLaw) q.presentation
    (fun h => .inl (q.words (w (h.trans_eq d.equality.symm)))) outside

/-- One uniform comparison over the entire candidate class. The trace
hypothesis only asks for the words above the spectral cutoff. -/
theorem global_maximum (localLaw : q.Realized)
    {I : Type} {Y : I → Type} [∀ i, MetricSpace (Y i)] [∀ i, CompactSpace (Y i)]
    (d : ∀ i, Surface (Y i))
    (w : ∀ i, 2.6779329066 ≤ (d i).eigenvalue → WordsAt q.chart (Y i)) :
    (2.67793290664785 < a.eigenvalue ∧ a.eigenvalue < 2.67793290664788) ∧
    ∀ i, (d i).eigenvalue ≤ a.eigenvalue ∧
      ((d i).eigenvalue = a.eigenvalue ↔ Nonempty (Y i ≃ᵢ K)) :=
  ⟨q.interval,fun i => q.maximum localLaw (d i) (w i)⟩

#print axioms maximum
#print axioms quantitative
#print axioms near
#print axioms global_maximum
end Quartic
end
end Klein.Hexagonal.Poisson
