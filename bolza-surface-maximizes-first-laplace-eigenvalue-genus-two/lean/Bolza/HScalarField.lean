import HScalarOpen
import TwentyHead
import TwentyPull
import WPointDisk

/-! # Measurable representatives with genuine open patches

On the interior of each tile prescribe the values in the triangle chart.
These prescriptions cannot conflict: two overlapping interiors would
give positive area to a null intersection. Values on the remaining
null set are set to zero. -/
namespace Bolza.Quasi.Surface.Layout
open Set MeasureTheory Mirrors Lens Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000

theorem interior_triangle : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    z ∈ interior Triangle.T := by
  apply (ae_withDensity_iff Triangle.weight_meas).mpr
  filter_upwards [ae_restrict_mem (Triangle.triangle_meas Triangle.P Triangle.Q),
    ae_restrict_of_ae Triangle.inside_or_outside] with z hz h
  rw [← Triangle.valid.image,Triangle.image] at hz
  exact fun _ => h hz

theorem cpx_nhds {z : Triangle.Plane} (h : z ∈ interior Triangle.T) :
    Triangle.cpx '' Triangle.T ∈ 𝓝 (Triangle.cpx z) := by
  have c : Continuous Triangle.cpx.symm :=
    Complex.continuous_re.prodMk Complex.continuous_im
  have n := c.continuousAt (x:=Triangle.cpx z)
  rw [ContinuousAt,Triangle.cpx.symm_apply_apply] at n
  have k : Triangle.cpx.symm ⁻¹' Triangle.T ∈ 𝓝 (Triangle.cpx z) := n (mem_interior_iff_mem_nhds.mp h)
  apply mem_of_superset k
  exact fun w hw => ⟨Triangle.cpx.symm w,hw,Triangle.cpx.apply_symm_apply w⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

theorem tile_interior (k : Fin 96) : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    q.grid.chart k z ∈ @interior X _ (q.grid.tile k) := by
  letI : TopologicalSpace (q.res.model (area_volume ν)).X := inferInstanceAs (TopologicalSpace X)
  have openWord (w : Word) : IsOpenMap (q.mirrors.act w) := by
    have e := (Frame.cont_word (f:=q.mirrors) q.lift centered charts w).isClosedEmbedding
      (Frame.inj_word q.mirrors w)
    apply (e.isEmbedding.isOpenEmbedding_of_surjective _).isOpenMap
    clear e
    induction w with
    | nil => exact Function.surjective_id
    | cons i w ih => exact (q.mirrors.g i).surjective.comp ih
  filter_upwards [interior_triangle] with z hz
  have h := PeriodDisk.patch_small (Triangle.inside ⟨z,interior_subset hz,rfl⟩)
  have n := centered.move.open_at centered.op centered.center q.center (Triangle.cpx z)
    h _ (cpx_nhds hz)
  rw [← image_comp] at n
  exact mem_interior_iff_mem_nhds.mpr ((openWord (Flag.word k)).image_mem_nhds n)

theorem tile_exclusive {k l : Fin 96} {x : X} (hl : l ≠ k)
    (hk : x ∈ @interior X _ (q.grid.tile k)) : x ∉ @interior X _ (q.grid.tile l) := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts centered.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4*Real.pi) ≠ 0)
  intro h
  have n : (q.grid.tile l ∩ q.grid.tile k : Set X) ∈ 𝓝 x :=
    inter_mem (mem_interior_iff_mem_nhds.mp h) (mem_interior_iff_mem_nhds.mp hk)
  exact (Measure.measure_pos_of_mem_nhds (area ν) n).ne' (q.grid.overlap hl)

/-- Distinct reduced words act differently on the marked surface. -/
theorem words_normal {u v : Word} (e : ∀ x, q.mirrors.act u x = q.mirrors.act v x) :
    Flag.normal u = Flag.normal v := by
  have rel := q.lift.relations (onto_center centered q.center)
  have h (z : Triangle.Plane) :
      q.grid.chart (Flag.normal u) z = q.grid.chart (Flag.normal v) z := by
    let x := p q.center (Triangle.cpx z)
    exact (Frame.reduce (f:=q.mirrors) rel u x).symm.trans
      ((e x).trans (Frame.reduce (f:=q.mirrors) rel v x))
  by_contra ne
  have empty : ∀ᵐ _ ∂area ν, False := by
    apply q.transfer
    intro _
    filter_upwards [q.tile_interior (Flag.normal u),q.tile_interior (Flag.normal v)] with z hu hv
    rw [h z] at hu
    exact q.tile_exclusive ne hv hu
  have zero : area ν Set.univ = 0 := by simpa [ae_iff] using empty
  have pos := area_volume ν
  rw [Measure.real,zero,ENNReal.toReal_zero] at pos
  exact (show 0 < 4*Real.pi by positivity).ne pos

attribute [local instance] Model.meas
variable {Y : Type*} [AddCommMonoid Y]

def newField (v : Fin 96 → Triangle.Plane → Y) (x : X) : Y :=
  ∑ k, (@interior X _ (q.grid.tile k)).indicator
    (Function.extend (fun z : Triangle.T => q.grid.chart k z)
      (fun z => v k z) (fun _ => 0)) x

theorem newField_meas [MeasurableSpace Y] [MeasurableAdd₂ Y]
    (v : Fin 96 → Triangle.Plane → Y) (mv : ∀ k, Measurable (v k)) :
    Measurable (q.newField v) := by
  apply Finset.measurable_sum
  intro k _
  let C : Triangle.T → X := fun z => q.grid.chart k z
  have E : MeasurableEmbedding C := emb q.res q.lengths q.orbit charts k
  exact (E.measurable_extend
    ((mv k).comp measurable_subtype_coe) measurable_const).indicator isOpen_interior.measurableSet

theorem newField_on (v : Fin 96 → Triangle.Plane → Y) (k : Fin 96)
    {z : Triangle.Plane} (hz : z ∈ Triangle.T)
    (hi : q.grid.chart k z ∈ @interior X _ (q.grid.tile k)) : q.newField v (q.grid.chart k z) = v k z := by
  rw [newField,Finset.sum_eq_single k]
  · rw [indicator_of_mem hi]
    let C : Triangle.T → X := fun w => q.grid.chart k w
    have E : MeasurableEmbedding C := emb q.res q.lengths q.orbit charts k
    exact E.injective.extend_apply
      (fun w : Triangle.T => v k w) (fun _ => 0) ⟨z,hz⟩
  · intro l _ hl
    exact indicator_of_not_mem (q.tile_exclusive hl hi) _
  · simp

theorem newField_on_ae (v : Fin 96 → Triangle.Plane → Y) (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, q.newField v (q.grid.chart k z) = v k z := by
  filter_upwards [interior_triangle,q.tile_interior k] with z hz hi
  exact q.newField_on v k (interior_subset hz) hi

/-- The base chart inherits a genuine local equality in the complex plane. -/
theorem newField_base (v : Fin 96 → Triangle.Plane → Y) {z : Triangle.Plane}
    (hz : z ∈ interior Triangle.T) (hi : q.grid.chart 0 z ∈ @interior X _ (q.grid.tile 0)) :
    ∀ᶠ w in 𝓝 (Triangle.cpx z), ∃ u ∈ Triangle.T, Triangle.cpx u = w ∧
      q.newField v (p q.center w) = v 0 u := by
  have h := PeriodDisk.patch_small (Triangle.inside ⟨z,interior_subset hz,rfl⟩)
  have c := (charts q.center).cont.continuousAt (Metric.isOpen_ball.mem_nhds h)
  have n : ∀ᶠ w in 𝓝 (Triangle.cpx z), p q.center w ∈ @interior X _ (q.grid.tile 0) :=
    c (isOpen_interior.mem_nhds hi)
  filter_upwards [cpx_nhds hz,n] with w hw hw'
  obtain ⟨u,hu,rfl⟩ := hw
  exact ⟨u,hu,rfl,q.newField_on v 0 hu hw'⟩

#print axioms words_normal
#print axioms newField_meas
#print axioms newField_on_ae
end
end Bolza.Quasi.Surface.Layout
