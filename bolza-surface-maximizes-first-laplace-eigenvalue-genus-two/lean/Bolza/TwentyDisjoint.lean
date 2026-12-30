import NineteenTilesDisk
import NineteenMeasure

/-! # Equal area forces the mirror triangles to be disjoint almost everywhere

If one triangle overlaps another on positive area, deleting that overlap
preserves the union but decreases the summed area below the area of the
surface. The argument needs only a one-sided bound for the model sector.
-/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {X : Type} [MeasurableSpace X]

theorem disjoint96 {μ : Measure X} [IsFiniteMeasure μ] {s : Fin 96 → Set X}
    (meas : ∀ i, MeasurableSet (s i)) (mass : ∀ i, μ.real (s i) ≤ Real.pi / 24)
    (vol : μ.real univ = 4*Real.pi) (cover : (⋃ i, s i) =ᵐ[μ] univ) :
    ∀ ⦃i j⦄, i ≠ j → AEDisjoint μ (s i) (s j) := by
  intro i j ne
  let t (k : Fin 96) := if k = i then s k \ s j else s k
  have sub (k : Fin 96) : t k ⊆ s k := by
    unfold t
    split
    · exact diff_subset
    · exact Subset.rfl
  have union : (⋃ k, t k) = ⋃ k, s k := by
    apply Subset.antisymm (iUnion_mono sub)
    intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp hy
    by_cases h : y ∈ s j
    · exact mem_iUnion.mpr ⟨j,by simpa [t,ne.symm] using h⟩
    · apply mem_iUnion.mpr
      refine ⟨k,?_⟩
      unfold t
      split
      · exact ⟨hk,h⟩
      · exact hk
  have sum : (∑ k, μ.real (t k)) = ∑ k, μ.real (s k) := by
    refine le_antisymm (Finset.sum_le_sum (fun k _ => measureReal_mono (sub k))) ?_
    calc
      _ ≤ ∑ _k : Fin 96, Real.pi / 24 := Finset.sum_le_sum (fun k _ => mass k)
      _ = μ.real (⋃ k, t k) := by
        rw [union,measureReal_congr cover,vol]
        norm_num
        ring
      _ ≤ _ := measureReal_iUnion_fintype_le _
  have same : μ.real (t i) = μ.real (s i) :=
    (Finset.sum_eq_sum_iff_of_le (fun k _ => measureReal_mono (μ:=μ) (sub k))).mp
      sum i (Finset.mem_univ _)
  simp only [t,if_pos rfl] at same
  have diff := measureReal_diff_add_inter (μ:=μ) (s:=s i) (meas j)
  change μ (s i ∩ s j) = 0
  exact (measureReal_eq_zero_iff).mp (by linarith only [diff,same])

#print axioms disjoint96

variable [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}

theorem orbit_disjoint
    (sys : PeriodDisk.BolzaSystole p) (charts : ∀ x, Disk.Chart ν (p x))
    (x : X) (f : Frame (Surface.area ν)) (w : Fin 96 → List (Fin 3))
    (ha : (Triangle.area Triangle.P Triangle.Q).real univ ≤ Real.pi / 24)
    (cover : (⋃ i, f.act (w i) '' baseTile p x) =ᵐ[Surface.area ν] univ) :
    ∀ ⦃i j⦄, i ≠ j → AEDisjoint (Surface.area ν) (f.act (w i) '' baseTile p x)
      (f.act (w j) '' baseTile p x) := by
  refine disjoint96 (s:=fun i => f.act (w i) '' baseTile p x)
    (fun i => (f.embedding _).measurableSet_image' (measurable_base sys x (charts x)))
    ?_ (Surface.area_volume ν) cover
  intro i
  have h := (f.carry (w i) (baseTile p x)).comp (Triangle.base_area sys x (charts x))
  rw [← measureReal_restrict_apply_univ,← h.map_eq,
    map_measureReal_apply h.measurable MeasurableSet.univ, preimage_univ]
  exact ha

#print axioms orbit_disjoint
end
end Bolza.Quasi.Mirrors
