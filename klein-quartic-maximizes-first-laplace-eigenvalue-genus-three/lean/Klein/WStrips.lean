import WCore

/-! # Disjoint positive-length subarcs of one bank

The indicators of dyadic subintervals of a single straight side
give an infinite orthogonal family for the actual arclength measure. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 31000

namespace Strips

private def e : Bank := (1,(Atlas.number 0).2)

private def r (n : ℕ) : ℝ := (1/2:ℝ)^n

private theorem anti : StrictAnti r :=
  fun _ _ h => pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h

private def strip (n : ℕ) : Set Sides :=
  {e} ×ˢ ((Subtype.val : Atlas.interval → ℝ) ⁻¹' Set.Ioo (r (n+1)) (r n))

private theorem measurable (n : ℕ) : MeasurableSet (strip n) :=
  (measurableSet_singleton e).prod (measurable_subtype_coe measurableSet_Ioo)

private theorem strip_pos (n : ℕ) : 0 < ν (strip n) := by
  have sub : Set.Ioo (r (n+1)) (r n) ⊆ Atlas.interval := by
    intro y hy
    have a : 0 < r (n+1) := by unfold r; positivity
    have b : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨le_trans (by norm_num : (-1:ℝ) ≤ 0) (a.trans hy.1).le,hy.2.le.trans b⟩
  have m : 0 < (Measure.count.prod dy) (strip n) := by
    rw [strip,Measure.prod_prod,Measure.count_singleton,one_mul,dy,
      comap_subtype_coe_apply (show MeasurableSet Atlas.interval from measurableSet_Icc),
      Set.image_preimage_eq_inter_range,Subtype.range_coe,Set.inter_eq_self_of_subset_left sub,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (anti (Nat.lt_succ_self n)))
  rw [ν,withDensity_apply _ (measurable n),
    setLIntegral_pos_iff sideWeight_cont.measurable.ennreal_ofReal]
  refine lt_of_lt_of_le m (measure_mono fun p hp => ⟨?_,hp⟩)
  apply (ENNReal.ofReal_pos.mpr _).ne'
  unfold sideWeight Atlas.density
  have pe : p.1 = e := hp.1
  rw [pe]
  apply div_pos
  · change 0 < ‖(Column.edgeP : ℂ)‖
    simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_pos Hurwitz.edge_range.1] using
      Hurwitz.edge_range.1
  · linarith only [(Atlas.conformal e.1 p.2 (abs_le.mpr p.2.property)).1]

private theorem strips_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (strip i) (strip j) := by
  refine Set.disjoint_left.mpr fun p hi hj => ?_
  rcases lt_or_gt_of_ne h with h | h
  · exact not_lt_of_ge (anti.antitone (Nat.succ_le_of_lt h)) (lt_trans hi.2.1 hj.2.2)
  · exact not_lt_of_ge (anti.antitone (Nat.succ_le_of_lt h)) (lt_trans hj.2.1 hi.2.2)

private def arc (n : ℕ) : EdgeL :=
  indicatorConstLp 2 (measurable n) (measure_ne_top ν _) 1

private theorem arc_ne (n : ℕ) : arc n ≠ 0 := by
  apply norm_pos_iff.mp
  rw [arc,norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,Measure.real_def]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (strip_pos n).ne' (measure_ne_top ν _)) _

private theorem arc_ae (n : ℕ) :
    ∀ᵐ x ∂ν, arc n x = (strip n).indicator (fun _ => (1:ℝ)) x := indicatorConstLp_coeFn

private theorem ortho : Pairwise fun i j => ⟪arc i,arc j⟫ = 0 := by
  intro i j h
  rw [innerL2]
  refine (integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [arc_ae i,arc_ae j] with p u v
  rw [u,v]
  by_cases a : p ∈ strip i
  · rw [Set.indicator_of_not_mem (Set.disjoint_left.mp (strips_disjoint h) a),mul_zero]
  · rw [Set.indicator_of_not_mem a,zero_mul]

theorem infinite_dim : ¬ FiniteDimensional ℝ EdgeL := by
  intro h
  haveI := (linearIndependent_of_ne_zero_of_inner_eq_zero arc_ne ortho).finite
  exact not_finite ℕ

#print axioms infinite_dim
end Strips
end
end Klein.Stability.Tiles.Triangulation.Standard
