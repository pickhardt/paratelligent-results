import RTemplate
import RWindowLocal

/-! A measure with the hyperbolic area formula in every centered
window is invariant under symmetries. The interiors cover the curve,
and equality on compact subsets is local. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

theorem window_nhds (x : S) :
    r.window x '' closedBall (0:ℂ) 0.753 ∈ 𝓝 (r.proj x) := by
  let u := r.cover.disk
  let f := r.frame x
  have o : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  have cone : ∀ᶠ z in 𝓝 (0:ℂ), Cone (u.chart f true z) := by
    filter_upwards [isOpen_ball.mem_nhds o] with z hz
    exact u.chart_valid f true (by simpa [mem_ball] using hz)
  have base : r.proj x = ofCone (u.chart f true 0) cone.self_of_nhds := by
    apply Subtype.ext
    change projector (r.point x) = projector (u.chart f true 0)
    rw [u.chart_zero,direct_triple]
    exact congrArg (fun z => projector (u.F z)) (r.frame_origin x).symm
  obtain ⟨z,tz,lift⟩ := LocalLine.inverse_arc (u.chart f true)
    (fun i => (u.chart_hol f true i).analyticAt (isOpen_ball.mem_nhds o))
    cone (u.chart_regular f true (by simp))
  rw [base]
  filter_upwards [lift,tz (closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<0.753))]
    with y h m
  obtain ⟨hy,eq⟩ := h
  let w := direct (a.light x) (z y)
  have wm : w ∈ closedBall (0:ℂ) 0.753 := by
    simpa only [Set.mem_preimage,w,mem_closedBall,dist_zero_right,direct_norm] using m
  have wi : ‖w‖ < 1 := (show ‖w‖ ≤ 0.753 by simpa [mem_closedBall] using wm).trans_lt (by norm_num)
  refine ⟨w,wm,?_⟩
  rw [r.window_in x wi,←eq]
  apply Subtype.ext
  change projector (r.image x w) = projector (u.chart f true (z y))
  rw [image,←r.frame_site x wi,Uniformizer.chart,direct_triple,
    show direct (a.light x) w = z y by unfold w; cases a.light x <;> simp [direct_value]]
  rfl

theorem window_lift (x : S) (E : Set KleinCurve) (hc : IsCompact E)
    (sub : E ⊆ r.window x '' closedBall (0:ℂ) 0.753) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ closedBall (0:ℂ) 0.753 ∧ r.window x '' K = E := by
  let D := closedBall (0:ℂ) 0.753
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have cw := (r.window_continuous x).mono (show D ⊆ ball (0:ℂ) 1 from
    closedBall_subset_ball (by norm_num))
  let V := D.restrict (r.window x) ⁻¹' E
  have cV : IsCompact V :=
    (hc.isClosed.preimage (continuousOn_iff_continuous_restrict.mp cw)).isCompact
  refine ⟨Subtype.val '' V,cV.image continuous_subtype_val,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  · ext y
    constructor
    · rintro ⟨z,⟨t,ht,rfl⟩,rfl⟩
      exact ht
    · intro hy
      obtain ⟨z,hz,rfl⟩ := sub hy
      exact ⟨z,⟨⟨z,hz⟩,hy,rfl⟩,rfl⟩

private theorem local_eq (ρ σ : Measure KleinCurve) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : ∀ y : KleinCurve, ∃ U ∈ 𝓝 y, ∀ E : Set KleinCurve, IsCompact E → E ⊆ U →
      ρ E = σ E) : ρ = σ := by
  let P := fun T : Set KleinCurve => ∀ E : Set KleinCurve, IsCompact E → E ⊆ closure T → ρ E = σ E
  have cmp (A : Set KleinCurve) (cA : IsCompact A) : P A := by
    refine cA.induction_on (p:=P) ?_ ?_ ?_ ?_
    · intro E _ he
      rw [closure_empty,Set.subset_empty_iff] at he
      simp [he]
    · intro A B s hB E cE he
      exact hB _ cE (he.trans (closure_mono s))
    · intro A B hA hB E cE he
      rw [closure_union] at he
      let L := E ∩ closure A
      let R := E ∩ closure B
      have cL : IsCompact L := cE.inter_right isClosed_closure
      have cR : IsCompact R := cE.inter_right isClosed_closure
      have cI := cL.inter_right cR.isClosed
      have e : L ∪ R = E := by
        rw [show L ∪ R = E ∩ (closure A ∪ closure B) from
          (Set.inter_union_distrib_left _ _ _).symm,Set.inter_eq_self_of_subset_left he]
      apply (ENNReal.add_left_inj (measure_ne_top ρ (L ∩ R))).mp
      rw [←e,measure_union_add_inter L cR.measurableSet,hA _ cL Set.inter_subset_right,
        hB _ cR Set.inter_subset_right,hA _ cI (fun _ hz => hz.1.2),
        measure_union_add_inter L cR.measurableSet]
    · intro z _
      obtain ⟨U,hu,hU⟩ := h z
      obtain ⟨T,ht,ct,tu⟩ := exists_mem_nhds_isClosed_subset hu
      refine ⟨T,mem_nhdsWithin_of_mem_nhds ht,?_⟩
      intro E cE he
      rw [ct.closure_eq] at he
      exact hU E cE (he.trans tu)
  letI : CompactSpace KleinCurve := Projectivization.compact
  apply Measure.ext
  intro E he
  rw [he.measure_eq_iSup_isCompact ρ,he.measure_eq_iSup_isCompact σ]
  exact iSup_congr fun A => iSup_congr fun _ => iSup_congr fun cA =>
    cmp A cA A cA subset_closure

variable [CompactSpace S]

theorem action_preserving (h : r.Fundamental) (ρ : Measure KleinCurve) [IsFiniteMeasure ρ]
    (all : ∀ (x : S) (E : Set ℂ), IsCompact E → E ⊆ closedBall (0:ℂ) 0.753 →
      ρ (r.window x '' E) = hyperbolicPatch E) (k : Symmetry.G) :
    MeasurePreserving (r.action h k) ρ ρ := by
  have m := (r.action h k).continuous.measurable
  refine ⟨m,local_eq _ _ ?_⟩
  intro y
  obtain ⟨p,rfl⟩ := r.onto h y
  obtain ⟨x,rfl⟩ := (a.move slides k).surjective p
  refine ⟨_,r.window_nhds (a.move slides k x),?_⟩
  intro E cE hE
  obtain ⟨K,cK,hK,eq⟩ := r.window_lift _ E cE hE
  have e : r.window (a.move slides k x) '' K = r.action h k '' (r.window x '' K) := by
    rw [Set.image_image]
    exact Set.image_congr fun z _ => r.action_window h k x z
  rw [Measure.map_apply m cE.measurableSet,←eq,e,
    Set.preimage_image_eq _ (r.action h k).injective,←e,all _ _ cK hK,all _ _ cK hK]

#print axioms window_nhds
#print axioms window_lift
#print axioms action_preserving
end Layout
end
end Klein.Stability.Tiles.Triangulation

