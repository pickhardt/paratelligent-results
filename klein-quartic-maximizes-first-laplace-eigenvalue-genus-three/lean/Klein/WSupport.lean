import VPolar
import VFace

/-! Every relatively open set in a closed chamber has positive area.
First retract along a radius to enter the open circular side, then
move a short distance in a direction strictly between the two rays. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
open Hurwitz
open Column (t₀)
open Filter _root_.Metric
open scoped Topology

private def cap : Set ℂ :=
  {z | ‖z‖ < 1 ∧ 2*z.re < Real.sqrt (t eta^2-3)*(1+‖z‖^2)}

private theorem cap_open : IsOpen cap :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_re)
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 2))))

private theorem radial {z : ℂ} (hz : z ∈ sector) {r : ℝ} (h : r ∈ Set.Ioo (0:ℝ) 1) :
    r • z ∈ cap := by
  have hs : 0 < Real.sqrt (t eta^2-3) := by
    rw [radial_sq]
    linarith only [Column.heightD.1]
  have k := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg z) h.2.le) hz.1
  change ‖r • z‖ < 1 ∧ _
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos h.1,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    norm_mul,Complex.norm_real]
  have w : 0 < 1-r*‖z‖^2 := by
    apply sub_pos.mpr
    refine lt_of_le_of_lt (mul_le_of_le_one_left (sq_nonneg ‖z‖) h.2.le) ?_
    nlinarith only [norm_nonneg z,hz.1]
  refine ⟨k,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hz.2.2.2 h.1.le,
    mul_pos hs (mul_pos (sub_pos.mpr h.2) w)]

private def wedgeOpen : Set ℂ :=
  {z | 0 < z.im ∧ Real.cos t₀ * z.im < Real.sin t₀ * z.re}

private theorem wedge_open : IsOpen wedgeOpen :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (continuous_const.mul Complex.continuous_im)
      (continuous_const.mul Complex.continuous_re))

theorem sector_inside (U : Set ℂ) (o : IsOpen U) {z : ℂ} (hz : z ∈ sector) (m : z ∈ U) :
    ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ sector := by
  have g : Continuous (fun r : ℝ => r • z) := continuous_id.smul continuous_const
  have g' : ∀ᶠ r : ℝ in 𝓝[<] 1, r • z ∈ U :=
    (g.continuousWithinAt.preimage_mem_nhdsWithin
      (o.mem_nhds (by simpa using m : (1:ℝ) • z ∈ U)))
  obtain ⟨r,mr,hr⟩ := (g'.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  let a : ℂ := ⟨4,1⟩
  have p : Continuous (fun ε : ℝ => r • z + ε • a) := by fun_prop
  have q := o.inter cap_open
  have u : r • z + (0:ℝ) • a ∈ U ∩ cap := by simpa using And.intro mr (radial hz hr)
  have p' : ∀ᶠ ε : ℝ in 𝓝[>] 0, r • z + ε • a ∈ U ∩ cap :=
    p.continuousWithinAt.preimage_mem_nhdsWithin (q.mem_nhds u)
  obtain ⟨ε,he,pe⟩ := (p'.and self_mem_nhdsWithin).exists
  refine ⟨(U ∩ cap) ∩ wedgeOpen,q.inter wedge_open,⟨_,he,?_⟩,?_⟩
  · change 0 < ε at pe
    simp only [wedgeOpen,Set.mem_setOf_eq,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      add_zero,a]
    have b : Real.cos t₀ < 4 * Real.sin t₀ := by linarith only [Column.ct.2,Column.st.1]
    constructor
    · linarith only [pe,mul_nonneg hr.1.le hz.2.1]
    · linarith only [mul_lt_mul_of_pos_left b pe,mul_le_mul_of_nonneg_left hz.2.2.1 hr.1.le]
  · rintro w ⟨⟨mw,d,e⟩,i,j⟩
    exact ⟨mw,d,i.le,j.le,e.le⟩

theorem face_full : Measure.IsOpenPosMeasure faceArea := by
  constructor
  intro E o m
  obtain ⟨U,oU,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨z,hz⟩ := m
  obtain ⟨V,v,n,h⟩ := sector_inside U oU z.property hz
  rw [faceArea,comap_subtype_coe_apply sector_compact.measurableSet]
  have sub : V ⊆ Subtype.val '' ((Subtype.val : sector → ℂ) ⁻¹' U) :=
    fun y hy => ⟨⟨y,(h hy).2⟩,(h hy).1,rfl⟩
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [euclid_area_measurable V v.measurableSet (by
    intro y hy
    simpa [mem_closedBall] using sector_bound (h hy).2),
    setLIntegral_pos_iff (by fun_prop)]
  refine lt_of_lt_of_le (v.measure_pos volume n) (measure_mono ?_)
  intro y hy
  have d : 0 < 1-‖y‖^2 := by nlinarith only [norm_nonneg y,(h hy).2.1]
  refine ⟨?_,hy⟩
  exact (ENNReal.ofReal_pos.mpr (show 0 < 4/(1-‖y‖^2)^2 by positivity)).ne'

theorem faces_full : Measure.IsOpenPosMeasure μ := by
  letI := face_full
  letI : Measure.IsOpenPosMeasure (Measure.count : Measure Symmetry.G) := by
    constructor
    rintro E _ ⟨x,h⟩
    exact ne_of_gt (lt_of_lt_of_le (by rw [Measure.count_singleton];exact zero_lt_one)
      (measure_mono (Set.singleton_subset_iff.mpr h)))
  unfold μ
  infer_instance

#print axioms sector_inside
#print axioms face_full
#print axioms faces_full
end
end Klein.Stability.Tiles.Triangulation.Standard
