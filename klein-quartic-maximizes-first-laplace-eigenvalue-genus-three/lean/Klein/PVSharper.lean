import PVComparison
import PVPrecision

/-! # The sharp scalar window and consequences for the comparison -/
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

theorem narrow (s : Reference a.calculus) :
    2.67793290664786302281385007934 < a.eigenvalue ∧ a.eigenvalue < 2.67793290664786302281385008335 := by
  rw [a.normalized]
  exact s.scalar.narrow

theorem separated {p : Marking} {ℓ : ℝ} (s : Reference a.calculus)
    (k : KleinPresentation K) (d : Surface Y) (e : Y ≃ᵢ Glued p) (h : FootData p)
    (sys : SystolicBound Y ℓ) (b : Tubes.Sakurai Y ℓ)
    (different : ¬Nonempty (Y ≃ᵢ K)) :
    0.00000290664786302281385007934 < a.eigenvalue - d.eigenvalue := by
  rcases Tubes.high_alternative b.bounds sys e h with low | iso
  · rw [← d.equality] at low
    linarith only [(narrow s).1,low]
  · obtain ⟨j⟩ := k.isometry
    exact False.elim (different (iso.map fun i => i.trans j.symm))

namespace Quartic
variable (q : Quartic a)

theorem stability (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → WordsAt q.chart Y)
    (nearby : a.eigenvalue - d.eigenvalue ≤ 0.00000000004786302281385007934) :
    ∃ h : Parameter, Nonempty (Glued (q.coordinates.P h) ≃ᵢ Y) ∧ ‖h‖ < 0.00000000182 ∧
      (h = 0 ↔ Nonempty (Y ≃ᵢ K)) ∧
      0.02633 * ‖h‖ ≤ a.eigenvalue - d.eigenvalue := by
  have high : 2.6779329066 ≤ d.eigenvalue := by
    linarith only [(narrow q.scalar).1,nearby]
  have cover : Comparison.Covered (q.family localLaw).chart Y :=
    fun _ => .inl (q.words (w high))
  obtain ⟨h,t,b,e,u⟩ := Comparison.stability (q.family localLaw) cover (high.trans_eq d.equality)
  obtain ⟨j⟩ := q.presentation.isometry
  refine ⟨h,t,b,e.trans ⟨fun i => i.map (fun z => z.trans j.symm),
    fun i => i.map (fun z => z.trans j)⟩,?_⟩
  rw [a.equality,d.equality,first_eq j]
  exact u

/-- Outside the spectral window the comparison is immediate. In the
window one obtains an isometry or a nonzero twelve-dimensional witness. -/
theorem alternative (localLaw : q.Realized) (d : Surface Y)
    (w : 2.6779329066 ≤ d.eigenvalue → ¬ Nonempty (Y ≃ᵢ K) → WordsAt q.chart Y) :
    Nonempty (Y ≃ᵢ K) ∨
    0.00000000004786302281385007934 < a.eigenvalue - d.eigenvalue ∨
    ∃ h : Parameter, Nonempty (Glued (q.coordinates.P h) ≃ᵢ Y) ∧ 0 < ‖h‖ ∧
      ‖h‖ < 0.00000000182 ∧ 0.02633 * ‖h‖ ≤ a.eigenvalue - d.eigenvalue := by
  by_cases i : Nonempty (Y ≃ᵢ K)
  · exact .inl i
  right
  rcases lt_or_ge 0.00000000004786302281385007934 (a.eigenvalue - d.eigenvalue) with g|g
  · exact .inl g
  obtain ⟨h,t,b,e,u⟩ := q.stability localLaw d (fun high => w high i) g
  exact .inr ⟨h,t,norm_pos_iff.mpr (mt e.mp i),b,u⟩

#print axioms alternative
#print axioms stability
#print axioms separated
end Quartic
end
end Klein.Hexagonal.Poisson
