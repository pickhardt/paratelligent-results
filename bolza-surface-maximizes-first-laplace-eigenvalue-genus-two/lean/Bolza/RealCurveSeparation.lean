import RealCurveCharts

/-! Separation and second countability on the canonical curve.
At a finite point with nonzero first coordinate, one chart contains
both it and infinity. For the remaining points the two open unit
disks are disjoint in the curve because their coordinates are reciprocal. -/
namespace Bolza.Geo.Quintic
open Filter Set Topology
noncomputable section
set_option maxHeartbeats 1400000

variable (q : Quintic)

def origin : locusOf q.rev := ⟨(0,0),by change (0:ℂ)^2 = q.rev 0; simp [rev]⟩

theorem origin_infinity : q.back q.origin = none := by simp [origin,back,inf]

instance countable : SecondCountableTopology q.Curve := by
  have hc := q.front_open.continuous.sumElim q.back_open.continuous
  have ho := q.front_open.isOpenMap.sumElim q.back_open.isOpenMap
  have hs : Function.Surjective (Sum.elim q.front q.back) := by
    intro u
    cases u with
    | some p => exact ⟨.inl p,q.front_some p⟩
    | none => exact ⟨.inr q.origin,q.origin_infinity⟩
  exact (ho.isQuotientMap hc hs).secondCountableTopology ho

private theorem in_chart {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {A : X → Y} (hA : IsOpenEmbedding A) {x y : X}
    (h : A x ≠ A y) : Disjoint (𝓝 (A x)) (𝓝 (A y)) := by
  have ne : x ≠ y := fun e => h (congrArg A e)
  have sep := (Filter.disjoint_map hA.injective).mpr (disjoint_nhds_nhds.mpr ne)
  rw [hA.map_nhds_eq,hA.map_nhds_eq] at sep
  exact sep

private def core {f : ℂ → ℂ} (A : locusOf f → q.Curve) :=
  A '' {p | ‖p.val.1‖ < 1}

private theorem core_mem {f : ℂ → ℂ} {A : locusOf f → q.Curve}
    (hA : IsOpenEmbedding A) (u : locusOf f) (h : u.val.1 = 0) :
    q.core A ∈ 𝓝 (A u) := by
  have hc : Continuous (fun p : locusOf f => ‖p.val.1‖) :=
    (continuous_fst.comp continuous_subtype_val).norm
  exact (hA.isOpenMap _ (isOpen_lt hc (continuous_const (y := (1:ℝ))))).mem_nhds
    ⟨u,show ‖u.val.1‖ < 1 by simp [h],rfl⟩

private theorem core_disjoint : Disjoint (q.core q.front) (q.core q.back) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,e⟩
  obtain ⟨he,_,k⟩ := q.chart_overlap u v e.symm
  change ‖u.val.1‖ < 1 at hu
  rw [he] at hu
  change ‖v.val.1⁻¹‖ < 1 at hu
  rw [norm_inv] at hu
  exact not_lt_of_ge hu.le ((one_lt_inv₀ (norm_pos_iff.mpr k)).mpr hv)

private theorem separate_infinity (p : locusOf q.f) :
    Disjoint (𝓝 (some p : q.Curve)) (𝓝 (none : q.Curve)) := by
  have hp : q.front p ≠ q.back q.origin := by rw [q.front_some,q.origin_infinity]; simp
  rw [← q.front_some,← q.origin_infinity]
  by_cases h : p.val.1 = 0
  · exact Filter.disjoint_iff.mpr ⟨_,q.core_mem q.front_open p h,
      _,q.core_mem q.back_open q.origin rfl,q.core_disjoint⟩
  obtain ⟨v,_,e⟩ := q.forward_chart p h
  rw [← e] at hp ⊢
  exact in_chart q.back_open hp

instance hausdorff : T2Space q.Curve := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y e
  cases x with
  | none =>
    cases y with
    | none => contradiction
    | some v => exact (q.separate_infinity v).symm
  | some u =>
    cases y with
    | none => exact q.separate_infinity u
    | some v =>
      rw [← q.front_some u,← q.front_some v] at e ⊢
      exact in_chart q.front_open e

#print axioms countable
#print axioms hausdorff
end
end Bolza.Geo.Quintic
