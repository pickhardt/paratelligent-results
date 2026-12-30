import HSheetGraph
import HSheetDisk
import HSheetPart

/-! Hyperbolic disk area determines the two-sheet measure of a quintic.
No global parametrization of either sheet by an analytic square root is
required. Instead one compares the coordinate densities on each local
graph, then glues the restrictions outside the finite exceptional set. -/
namespace Bolza.Crossing.Uniformized
open MeasureTheory Filter Topology Metric Set Stereo
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Geo.Moduli} (M : Uniformized X) {t : M.Y.Curve → ℂ}

/-- In a regular affine coordinate the lift into the centered disk
has nonzero derivative. The factor 2 is the metric scale at the origin. -/
def SheetCharts (t : M.Y.Curve → ℂ) : Prop :=
  ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 →
    ∃ Z y : ℂ → ℂ, AnalyticAt ℂ Z z ∧ Z z = 0 ∧ deriv Z z ≠ 0 ∧
      t (M.Y.aff (z,w)) = (2 * deriv Z z)⁻¹ ∧
      AnalyticAt ℂ y z ∧ y z = w ∧
      (∀ᶠ q in 𝓝 z, y q^2 = M.Y.f q) ∧
      (∀ᶠ q in 𝓝 z, M.cover (M.Y.aff (z,w)) (Z q) = M.Y.aff (q,y q))

theorem sheet_nonzero (h : M.SheetCharts t) :
    ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 → t (M.Y.aff (z,w)) ≠ 0 := by
  intro z w a n
  obtain ⟨Z,y,_,_,nz,e,_⟩ := h z w a n
  rw [e]
  exact inv_ne_zero (mul_ne_zero (by norm_num) nz)

theorem sheet_density (h : M.SheetCharts t) {x : M.Y.Curve} {Z y : ℂ → ℂ} {z : ℂ}
    (b : Z z ∈ ball (0:ℂ) 1) (d : DifferentiableAt ℂ Z z) (c : ContinuousAt y z)
    (n : y z ≠ 0) (r : ∀ᶠ v in 𝓝 z, y v^2 = M.Y.f v)
    (e : ∀ᶠ v in 𝓝 z, M.cover x (Z v) = M.Y.aff (v,y v)) :
    Stereo.weight (t (M.Y.aff (z,y z))) = ENNReal.ofReal |(fderiv ℝ Z z).det| *
      ENNReal.ofReal (Disk.den (Z z)) := by
  obtain ⟨D,g,a,o,u,w,ag,q,rg,eg⟩ := h z (y z) r.self_of_nhds n
  rw [w]
  apply Sheet.area_scale (x:=x) M.centered b d a.differentiableAt o u
  have same := Sheet.root_unique ag.continuousAt c q n rg r
  filter_upwards [same,eg,e] with v hv ka kb
  rw [e.self_of_nhds,ka,hv,kb]

theorem sheet_local (mt : Measurable fun x => ‖t x‖) (h : M.SheetCharts t)
    (z w : ℂ) (r : w^2 = M.Y.f z) (n : w ≠ 0) :
    ∃ U : Set M.Y.Curve, IsOpen U ∧ M.Y.aff (z,w) ∈ U ∧
      M.ν.restrict U = (sheetMeasure t).restrict U := by
  obtain ⟨Z,y,az,o,_,_,ay,ey,ry,e⟩ := h z w r n
  let x := M.Y.aff (z,w)
  let G (q : ℂ) := M.Y.aff (q,y q)
  have ny : y z ≠ 0 := ey.trans_ne n
  have a : ∀ᶠ q in 𝓝 z, Z q ∈ ball (0:ℂ) 1 ∧ DifferentiableAt ℂ Z q ∧
      (y q^2 = M.Y.f q ∧ y q ≠ 0) ∧ M.cover x (Z q) = G q ∧
      Stereo.weight (t (G q)) = ENNReal.ofReal |(fderiv ℝ Z q).det| *
        ENNReal.ofReal (Disk.den (Z q)) := by
    have b : Z z ∈ ball (0:ℂ) 1 := by rw [o]; exact mem_ball_self one_pos
    filter_upwards [az.continuousAt.eventually (isOpen_ball.eventually_mem b),
      az.eventually_analyticAt,ay.eventually_continuousAt,ay.continuousAt.eventually_ne ny,
      eventually_eventually_nhds.mpr ry,eventually_eventually_nhds.mpr e]
      with q hq dz cy nq sq k
    exact ⟨hq,dz.differentiableAt,⟨sq.self_of_nhds,nq⟩,k.self_of_nhds,
      M.sheet_density h hq dz.differentiableAt cy nq sq k⟩
  obtain ⟨S,sub,mS,hz⟩ := _root_.mem_nhds_iff.mp a
  have k (q : ℂ) (hq : q ∈ S) : M.cover x (Z q) = G q := (sub hq).2.2.2.1
  have d (q : ℂ) (hq : q ∈ S) : DifferentiableAt ℂ Z q := (sub hq).2.1
  have mid : G '' S ∈ 𝓝 (M.Y.aff (z,y z)) :=
    Sheet.graph_nhds (mS.mem_nhds hz) ay.continuousAt ny (fun _ b => (sub b).2.2.1.1)
  rw [ey] at mid
  refine ⟨interior (G '' S),isOpen_interior,mem_interior_iff_mem_nhds.mpr mid,?_⟩
  ext1 V mV
  rw [Measure.restrict_apply mV,Measure.restrict_apply mV]
  have mU := mV.inter (isOpen_interior (s:=G '' S)).measurableSet
  obtain ⟨A,ma,subA,eq⟩ := Sheet.graph_subset (M.charts x).meas mS.measurableSet k d mU
    (inter_subset_right.trans interior_subset)
  have hr (q : ℂ) (hq : q ∈ A) : y q^2 = M.Y.f q ∧ y q ≠ 0 := (sub (subA hq)).2.2.1
  rw [Stereo.sheet_graph mt ma mU eq hr,← eq]
  exact Sheet.disk_integral (M.charts x) ma (Stereo.graph_inj (fun q b => (hr q b).1))
    (fun q b => k q (subA b)) (fun _ b => (sub (subA b)).1)
    (fun q b => d q (subA b)) _ (fun _ b => (sub (subA b)).2.2.2.2)

theorem sheetMeasure_eq (t : M.Y.Curve → ℂ) (mt : Measurable fun x => ‖t x‖)
    (h : M.SheetCharts t) : M.ν = Stereo.sheetMeasure t := by
  haveI := M.diffuse
  haveI := Stereo.sheet_diffuse t
  let G : Set M.Y.Curve := {x | ∃ z w : ℂ, w^2 = M.Y.f z ∧ w ≠ 0 ∧ x = M.Y.aff (z,w)}
  apply Sheet.glue G (regular_ae M.ν) (regular_ae (Stereo.sheetMeasure t))
  rintro _ ⟨z,w,r,n,rfl⟩
  exact M.sheet_local mt h z w r n

def sheets_of_charts (t : M.Y.Curve → ℂ) (mt : Measurable fun x => ‖t x‖)
    (h : M.SheetCharts t) : Stereo.Sheets M.ν :=
  Stereo.sheets t mt (M.sheet_nonzero h) (M.sheetMeasure_eq t mt h)

#print axioms sheet_local
#print axioms sheetMeasure_eq
#print axioms sheets_of_charts
end
end Bolza.Crossing.Uniformized
