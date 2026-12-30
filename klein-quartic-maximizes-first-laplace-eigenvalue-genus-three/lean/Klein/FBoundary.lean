import FNeumann
import FFCut
/-! # Metric systole test in genus three
The mass is arbitrary. This accommodates all constant normalizations of
two-dimensional Hausdorff measure. Both volume comparisons use the same
distance and the same measure as the variational infimum.
-/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Klein.Sys
variable {X : Type} [MetricSpace X] {ℓ : ℝ}

def BoundaryBounds (X : Type) [MetricSpace X] (ℓ : ℝ) : Prop :=
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let μ := (μH[2] : Measure X)
  0 < μ.real univ ∧ ∃ ρ : X → ℝ, (∀ x, 0 ≤ ρ x) ∧ LipschitzWith 1 ρ ∧
    (∀ t : ℝ, 0 ≤ t → area μ ρ t * (4*π) ≤ μ.real univ * ℓ * sinh t) ∧
    ∀ s t : ℝ, 0 < s → s ≤ t → area μ ρ t * sinh s ≤ area μ ρ s * sinh t

section
variable [MeasurableSpace X] [BorelSpace X]

theorem of_cut {ρ : X → ℝ} {c : ℝ} (nn : ∀ x, 0 ≤ ρ x) (lip : LipschitzWith 1 ρ)
    (cp : 0 < c) (total : (μH[2] : Measure X).real univ = c * (8*π))
    (f : CutFormula (area μH[2] ρ) (c*ℓ)) : BoundaryBounds X ℓ := by
  borelize X
  refine ⟨total.symm ▸ mul_pos cp (by positivity),ρ,nn,lip,?_,f.ratio⟩
  intro t ht
  rw [total]
  convert mul_le_mul_of_nonneg_right (f.upper t ht) (by positivity : 0 ≤ 4*π) using 1
  ring

theorem of_distance {S : Set X} {c : ℝ} (cp : 0 < c)
    (total : (μH[2] : Measure X).real univ = c * (8*π))
    (f : CutFormula (area μH[2] (fun x => infDist x S)) (c*ℓ)) : BoundaryBounds X ℓ :=
  of_cut (fun _ => infDist_nonneg) (lipschitz_infDist_pt S) cp total f

end
variable [CompactSpace X]
theorem metric_bound (b : BoundaryBounds X ℓ) (small : ℓ * sinh R ≤ 4*π) :
    first X < 2.677930 := by
  borelize X
  let μ := (μH[2] : Measure X)
  obtain ⟨mp,ρ,nn,lip,cap,ratio⟩ := b
  haveI : IsFiniteMeasure μ := by
    refine ⟨lt_top_iff_ne_top.mpr ?_⟩
    intro ht
    apply mp.ne'
    change μ.real univ = 0
    rw [measureReal_def,ht,ENNReal.toReal_top]
  let K := μ.real univ / sinh R
  have p : Profile μ ρ K := by
    refine ⟨nn,lip,div_pos mp sinh_pos_R,(div_mul_cancel₀ _ sinh_pos_R.ne').symm,?_,ratio⟩
    intro t ht
    have u := cap t ht
    have c := mul_le_mul_of_nonneg_left small mp.le
    have l : μ.real univ * ℓ ≤ K * (4*π) := by
      unfold K
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ sinh_pos_R).mpr (by rw [mul_assoc]; exact c)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*π)
    exact u.trans ((mul_le_mul_of_nonneg_right l (sinh_nonneg_iff.mpr ht)).trans_eq
      (mul_right_comm _ _ _))
  exact p.bound

theorem area_obstruction (b : BoundaryBounds X ℓ) (high : 2.677930 ≤ first X) :
    4*π < ℓ * sinh R :=
  lt_of_not_ge fun h => not_le.mpr (metric_bound b h) high

theorem metric_systole (b : BoundaryBounds X ℓ) (high : 2.677930 ≤ first X) :
    3.92932 < ℓ :=
  lt_of_mul_lt_mul_right (Klein.Sys.volume.trans (area_obstruction b high)) sinh_pos_R.le

#print axioms of_distance
#print axioms metric_systole
end
end Klein.Hexagonal.Tubes
