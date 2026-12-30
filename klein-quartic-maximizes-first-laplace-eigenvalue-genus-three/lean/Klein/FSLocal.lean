import FSArea
import FSUpper

/-! Every compact set near a chamber point can be pulled back to a compact
subset of the centered disk, preserving reference area. -/
namespace Klein.Hexagonal.Stretch
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open scoped ComplexConjugate Topology
variable {u : UpperUniformization} {g : ℝ} {X : Type} [MetricSpace X]
  {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

theorem point_law (s : ScalarInputs u g) (x : Faces) :
    ∃ V ∈ 𝓝 (0:ℂ), ContinuousOn (point s x) V ∧
      ∀ A ⊆ V, IsCompact A → u.area (point s x '' A) = hypArea A := by
  let f := (s.analysis.realized u).tiling.chambers.layout.frame x
  let b := (item x.1).sign
  let D := closedBall (0:ℂ) 0.753
  let d := u.data.disk.uniformizer
  have c : ContinuousOn (centerChart s x) D := by
    intro z hz
    have n : ‖z‖ < 1 := (mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num)
    exact (f.signed_diff b n).continuousAt.continuousWithinAt
  have t : MapsTo (centerChart s x) D (ball (0:ℂ) 1) := by
    intro z hz
    exact mem_ball_zero_iff.mpr (chart_in s x ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num)))
  have eq : EqOn (point s x) (d.mapDisk ∘ centerChart s x) D := by
    intro z hz
    exact (u.data.disk.reads _ (mem_ball_zero_iff.mp (t hz))).symm
  obtain ⟨U,o,i,a⟩ := u.local_area.disk.charts d
    (fun z hz => u.data.disk.reads _ hz) f b 0 (mem_closedBall_self (by norm_num))
  refine ⟨U ∩ D,inter_mem (o.mem_nhds i) (closedBall_mem_nhds _ (by norm_num)),
    ((d.map_cont.comp c t).congr eq).mono inter_subset_right,?_⟩
  intro A hA cp
  have sd := hA.trans inter_subset_right
  rw [image_congr (eq.mono sd)]
  exact (a A cp (hA.trans inter_subset_left) sd).trans (euclid_area A cp sd)

theorem small_lift (s : ScalarInputs u g) (x : Faces) {V : Set ℂ}
    (v : V ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 x, ∀ K ⊆ U, IsCompact K → ∃ A ⊆ V,
      IsCompact A ∧ point s x '' A = u.placeMap '' K ∧ μ K = hypArea A := by
  obtain ⟨W,n,c,a⟩ := point_law s x
  obtain ⟨d,p,t⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem v n)
  let D := closedBall (0:ℂ) d
  have bd := isCompact_closedBall (0:ℂ) d
  letI : CompactSpace D := isCompact_iff_compactSpace.mp bd
  let F : D → KleinCurve := fun z => point s x z
  have cF : Continuous F := continuousOn_iff_continuous_restrict.mp
    (c.mono (t.trans inter_subset_right))
  have m := point_around s x D (closedBall_mem_nhds _ p)
  rw [point_zero] at m
  refine ⟨_,(cont_place u).continuousAt.preimage_mem_nhds m,?_⟩
  intro K hK cp
  let T := F ⁻¹' (u.placeMap '' K)
  have q : IsCompact T := ((cp.image (cont_place u)).isClosed.preimage cF).isCompact
  let A := (Subtype.val : D → ℂ) '' T
  have hA : A ⊆ D := by rintro _ ⟨z,_,rfl⟩; exact z.property
  have ac : IsCompact A := q.image continuous_subtype_val
  have im : point s x '' A = u.placeMap '' K := by
    ext z
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact hy
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,hb,e⟩ := hK hy
      refine ⟨b,⟨⟨b,hb⟩,?_,rfl⟩,e⟩
      exact ⟨y,hy,e.symm⟩
  refine ⟨A,hA.trans (t.trans inter_subset_left),ac,im,?_⟩
  rw [← u.compact_image K cp,← im]
  exact a A (hA.trans (t.trans inter_subset_right)) ac

theorem compact_mass [MeasurableSpace X] [BorelSpace X] (u : UpperUniformization)
    (m : Faces → ℂ) (w : KleinCurve → ℝ) (e : KleinCurve ≃ₜ X)
    {K : Set Faces} (c : IsCompact K) :
    Measure.map e (volumeOn u m w) ((e ∘ u.placeMap) '' K) = frames u m w K := by
  have im := c.image (cont_place u)
  rw [image_comp,Measure.map_apply e.continuous.measurable (im.image e.continuous).measurableSet,
    preimage_image_eq _ e.injective,volumeOn,Measure.map_apply (cont_place u).measurable im.measurableSet]
  let L := u.placeMap ⁻¹' (u.placeMap '' K)
  have sub : K ⊆ L := subset_preimage_image _ _
  have same : μ L = μ K := (u.measure.measure_preimage im.measurableSet.nullMeasurableSet).trans
    (u.compact_image K c)
  have zero : μ (L \ K) = 0 := by
    rw [measure_diff sub c.measurableSet.nullMeasurableSet (measure_ne_top _ _),same,tsub_self]
  have ac : frames u m w ≪ μ := withDensity_absolutelyContinuous _ _
  have d := measure_diff_add_inter (μ:=frames u m w) L c.measurableSet
  rwa [ac zero,zero_add,inter_eq_self_of_subset_right sub,eq_comm] at d

#print axioms small_lift
#print axioms compact_mass
end
end Klein.Hexagonal.Stretch
