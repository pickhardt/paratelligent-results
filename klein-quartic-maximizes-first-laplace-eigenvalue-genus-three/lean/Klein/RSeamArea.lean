import RQuot
import RSeamPolar

/-! Area almost-everywhere uniqueness implies common interior lifts.
After projection, the image of any closed subdisk is compact. Its
distance function gives a continuous test, even across the seams. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Filter Topology
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}

namespace Disks
variable (b : Disks d)

theorem projected_point (x : S) (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    SamePoint (b.p (d.pt x z)) (orientTriple (d.orientation x) (b.P x z)) := by
  have h : ‖z‖ < 1 := by simpa [mem_ball] using hz
  have sq := (b.transition x z h).self_of_nhds
  rw [show diskChange z (b.turn x z) 0 = z by simp [diskChange]] at sq
  obtain ⟨c,hc,e⟩ := sq
  let o := d.orientation x
  refine ⟨direct o c,(map_ne_zero_iff (direct o) (direct o).injective).mpr hc,?_⟩
  funext i
  have v := congrArg (direct o) (congrFun e i)
  change direct o (direct o (b.p (d.pt x z) i)) = direct o (c * b.P x z i) at v
  rw [direct_mul] at v
  have w (t : ℂ) : direct o (direct o t) = t := by cases o <;> simp [direct_value]
  rw [w] at v
  exact v

theorem projected_disk (x : S) :
    ContinuousOn (fun z => b.projection (d.pt x z)) (ball (0:ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  let f (z : ball (0:ℂ) 1) := orientTriple (d.orientation x) (b.P x z)
  have h (z : ball (0:ℂ) 1) : Cone (f z) :=
    let g := turned (b.jet x z.property) (d.orientation x)
    ⟨g.ne,g.curve⟩
  have hf (i : Fin 3) : Continuous (fun z => f z i) := by
    have cm := (direct (d.orientation x)).toLinearMap.continuous_of_finiteDimensional
    exact cm.comp (continuousOn_iff_continuous_restrict.mp (b.hol x i).continuousOn)
  apply (continuous_ofCone hf h).congr
  intro z
  symm
  have e := b.frame (d.pt x z)
  exact (ofCone_eq ⟨e.ne,e.curve⟩ (h z)).mpr (b.projected_point x z z.property)

variable [OpensMeasurableSpace S] [IsFiniteMeasure μ]

theorem dense_of_ae (ordinary : ∀ᵐ y ∂μ, Ordinary b y) : InteriorDense b := by
  intro x
  suffices hh : (0:ℂ) ∈ closure {z | Ordinary b (d.pt x z)} by
    obtain ⟨s,hs,ts⟩ := mem_closure_iff_seq_limit.mp hh
    exact ⟨s,ts,hs⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let r := min (ε/2) (0.5:ℝ)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have ri : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ru : r ≤ 0.753 := le_trans (min_le_right _ _) (by norm_num)
  have re : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let D := (fun z => b.projection (d.pt x z)) '' closedBall (0:ℂ) r
  have hd : IsClosed D := ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn
    ((b.projected_disk x).mono (closedBall_subset_ball ri))).isClosed
  have nonempty : D.Nonempty := ⟨_,0,mem_closedBall_self hr.le,rfl⟩
  let δ (y : S) := infDist (b.projection y) D
  have c : Continuous δ := (continuous_infDist_pt D).comp b.project_continuous
  by_contra missing
  have pos : ∀ᵐ y ∂μ, 0 < δ y := by
    filter_upwards [ordinary] with y hy
    apply (hd.not_mem_iff_infDist_pos nonempty).mp
    rintro ⟨z,hz,ez⟩
    have e := hy _ ((b.project_eq _ _).mp ez)
    exact missing ⟨z,show Ordinary b (d.pt x z) by rw [e];exact hy,
      by rw [dist_comm]; exact lt_of_le_of_lt (mem_closedBall.mp hz) re⟩
  obtain ⟨z,hz,n⟩ := patch_test (d:=d) x hr ru δ c pos
  exact n (infDist_zero_of_mem (show b.projection (d.pt x z) ∈ D from
    ⟨z,by simpa [mem_closedBall] using hz,rfl⟩))

theorem meets_of_ae (ordinary : ∀ᵐ y ∂μ, Ordinary b y) : Meets b :=
  b.join (b.dense_of_ae ordinary)

omit [OpensMeasurableSpace S] [IsFiniteMeasure μ] in
theorem ordinary_of_null {W : Set S} (null : μ W = 0)
    (off : ∀ x, x ∉ W → Ordinary b x) : ∀ᵐ x ∂μ, Ordinary b x := by
  apply ae_iff.mpr
  apply measure_mono_null _ null
  intro x hx
  exact Classical.byContradiction (fun h => hx (off x h))

theorem meets_of_null {W : Set S} (null : μ W = 0)
    (off : ∀ x, x ∉ W → Ordinary b x) : Meets b :=
  b.meets_of_ae (b.ordinary_of_null null off)

#print axioms projected_disk
#print axioms meets_of_null
#print axioms dense_of_ae
#print axioms meets_of_ae
end Disks
end
end Klein.Stability.Tiles.Triangulation
