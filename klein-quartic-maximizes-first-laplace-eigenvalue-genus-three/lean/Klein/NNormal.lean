import NStop

/-! # The normal data of a coloured surface
Every field of `Normals` that concerns distance, area or gradients is constructed
from the colouring. Only the Gauss-Bonnet numbers and the markings remain. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l} {c : Primitive.L}

theorem code_measurable (i : ℕ) : Measurable fun s : ℝ => (i:ℝ)+s/l i := (measurable_id.div_const (l i)).const_add (i:ℝ)

theorem length_finite (l : ℕ → ℝ) (c : Primitive.L) : IsFiniteMeasure (lengthOn (l := l) c) := by
  refine ⟨?_⟩
  rw [lengthOn,Measure.finset_sum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  rw [Measure.map_apply (code_measurable i) .univ,preimage_univ,Measure.restrict_apply_univ,Real.volume_Ico]
  exact ENNReal.ofReal_lt_top

include G in
theorem length_mass (n : c.Nodup) : (lengthOn (l := l) c).real univ = (c.map l).sum := by
  rw [measureReal_def,lengthOn,Measure.finset_sum_apply]
  have e : ∀ i ∈ c.toFinset, ((volume.restrict (Ico 0 (l i))).map fun s => (i:ℝ)+s/l i) univ = ENNReal.ofReal (l i) := by
    intro i _
    rw [Measure.map_apply (code_measurable i) .univ,preimage_univ,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero]
  rw [Finset.sum_congr rfl e,←ENNReal.ofReal_sum_of_nonneg fun i _ => (G.positive i).le,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => (G.positive i).le)]
  exact List.sum_toFinset l n

/-- The rays on one side. -/
def Colour.rays {side : S.Point → Bool} (C : Colour G c side) (h : S.Discrete) (E : Embedded G c) (n : c.Nodup) (e : Bool) :
    Primitive.Lifted.Rays (c.map l).sum where
  length := lengthOn (l := l) c
  finite := length_finite l c
  mass := length_mass (G := G) n
  stop := stopAt G c (C.sign e)
  measurable := stop_measurable h E (C.signs e)

theorem cylinder_integral {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂((volume.restrict (Ioc (0:ℝ) 0.9)).prod (lengthOn (l := l) c)) =
      ∑ i ∈ c.toFinset, ∫⁻ p in Ioc (0:ℝ) 0.9 ×ˢ Ico 0 (l i), f (p.1,(i:ℝ)+p.2/l i) ∂(volume : Measure V) := by
  haveI := length_finite l c
  rw [lintegral_prod_symm _ hf.aemeasurable]
  have m : Measurable fun y => ∫⁻ x in Ioc (0:ℝ) 0.9, f (x,y) := hf.lintegral_prod_left'
  rw [lengthOn,lintegral_finset_sum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_map m (code_measurable i),Measure.volume_eq_prod,←Measure.prod_restrict]
  have k : Measurable fun p : ℝ × ℝ => f (p.1,(i:ℝ)+p.2/l i) := hf.comp (measurable_fst.prodMk ((code_measurable i).comp measurable_snd))
  rw [lintegral_prod_symm _ k.aemeasurable]

variable {side : S.Point → Bool}

/-- The rays sweep out the area near the curves. -/
theorem rays_area (C : Colour G c side) (h : Closed S) (hc : c ≠ []) (E : Embedded G c) (n : c.Nodup) (e : Bool) :
    Measure.map (footAt G (C.sign e)) (C.rays h.discrete E n e).area = (h.area G.loops).restrict (strip G c side e) := by
  set sg := C.sign e
  have hsg : Signs sg := C.signs e
  have mP := foot_measurable G sg
  let D (i : ℕ) : Set S.Point := S.project '' (push G i (sg i) '' seen G c sg i)
  have mQ (i : ℕ) := seen_measurable h.discrete E hsg i
  have mK (i : ℕ) : MeasurableSet (push G i (sg i) '' seen G c sg i) :=
    (mQ i).image_of_continuousOn_injOn (push_cont G i _).continuousOn (push_inj G i (hsg i)).injOn
  have inj (i : ℕ) (hi : i ∈ c) : InjOn S.project (push G i (sg i) '' seen G c sg i) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ k
    rw [(seen_unique h.discrete E hsg hi hi hp hq k).2]
  have piece (i : ℕ) (hi : i ∈ c) := area_piece G h (mK i) (inj i hi)
  have ae : strip G c side e =ᵐ[h.area G.loops] ⋃ i ∈ c.toFinset, D i := by
    filter_upwards [seen_cover C h hc E e] with x hx
    refine propext ⟨fun k => ?_,fun k => ?_⟩
    · obtain ⟨i,hi,m⟩ := hx k
      exact mem_biUnion (List.mem_toFinset.mpr hi) m
    · obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp k
      obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := k
      exact seen_strip C h.discrete E e (List.mem_toFinset.mp hi) hp
  rw [Measure.restrict_congr_set ae]
  ext T hT
  have mv : MeasurableSet (C.rays h.discrete E n e).visible := measurableSet_lt measurable_fst
    ((C.rays h.discrete E n e).measurable.comp measurable_snd)
  have mPT := mP hT
  have left : Measure.map (footAt G sg) (C.rays h.discrete E n e).area T =
      ∑ i ∈ c.toFinset, ∫⁻ p in seen G c sg i ∩ (fun p => S.project (push G i (sg i) p)) ⁻¹' T, swell p.1 ∂(volume : Measure V) := by
    rw [Measure.map_apply mP hT,Primitive.Lifted.Rays.area,withDensity_apply _ mPT,Measure.restrict_restrict mPT,
      ←lintegral_indicator (mPT.inter mv)]
    have mf : Measurable (indicator (footAt G sg ⁻¹' T ∩ (C.rays h.discrete E n e).visible) fun p : ℝ × ℝ => ENNReal.ofReal (Real.cosh p.1)) :=
      (swell_measurable.comp measurable_fst).indicator (mPT.inter mv)
    refine (cylinder_integral mf).trans (Finset.sum_congr rfl fun i _ => ?_)
    have mB : MeasurableSet (Ioc (0:ℝ) 0.9 ×ˢ Ico 0 (l i)) := measurableSet_Ioc.prod measurableSet_Ico
    have mC : MeasurableSet (seen G c sg i ∩ (fun p => S.project (push G i (sg i) p)) ⁻¹' T) :=
      (mQ i).inter ((S.project_cont.comp (push_cont G i (sg i))).measurable hT)
    rw [←lintegral_indicator mB,←lintegral_indicator mC]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ioc (0:ℝ) 0.9 ×ˢ Ico 0 (l i)
    · rw [indicator_of_mem hp]
      have q : ((p.1,(i:ℝ)+p.2/l i) ∈ footAt G sg ⁻¹' T ∩ (C.rays h.discrete E n e).visible) ↔
          p ∈ seen G c sg i ∩ (fun p => S.project (push G i (sg i) p)) ⁻¹' T := by
        rw [mem_inter_iff,mem_preimage,foot_code G sg i p.1 hp.2]
        exact ⟨fun k => ⟨⟨hp.1,hp.2,k.2⟩,k.1⟩,fun k => ⟨k.2,k.1.2.2⟩⟩
      by_cases r : p ∈ seen G c sg i ∩ (fun p => S.project (push G i (sg i) p)) ⁻¹' T
      · rw [indicator_of_mem r,indicator_of_mem (q.mpr r)]; rfl
      · rw [indicator_of_not_mem r,indicator_of_not_mem (fun k => r (q.mp k))]
    · rw [indicator_of_not_mem hp,indicator_of_not_mem fun k => hp ⟨k.1.1,k.1.2.1⟩]
  have disj : (↑c.toFinset : Set ℕ).PairwiseDisjoint fun i => T ∩ D i := by
    intro i hi j hj ij
    refine disjoint_left.mpr ?_
    rintro x ⟨_,_,⟨p,hp,rfl⟩,rfl⟩ ⟨_,_,⟨q,hq,rfl⟩,k⟩
    exact ij (seen_unique h.discrete E hsg (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) hp hq k.symm).1
  rw [left,Measure.restrict_apply hT,inter_iUnion₂,
    measure_biUnion_finset disj fun i hi => hT.inter (piece i (List.mem_toFinset.mp hi)).1]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨_,k⟩ := piece i (List.mem_toFinset.mp hi)
  have mp := push_area G i (hsg i)
  rw [←Measure.restrict_apply hT,k,Measure.map_apply S.project_cont.measurable hT,
    Measure.restrict_apply (S.project_cont.measurable hT),
    ←mp.measure_preimage ((S.project_cont.measurable hT).inter (mK i)).nullMeasurableSet]
  have s : push G i (sg i) ⁻¹' (S.project ⁻¹' T ∩ push G i (sg i) '' seen G c sg i) =
      seen G c sg i ∩ (fun p => S.project (push G i (sg i) p)) ⁻¹' T := by
    rw [preimage_inter,preimage_image_eq _ (push_inj G i (hsg i)),inter_comm]; rfl
  rw [s]
  have mm : MeasurableSet (seen G c sg i ∩ (fun p => S.project (push G i (sg i) p)) ⁻¹' T) :=
    (mQ i).inter ((S.project_cont.comp (push_cont G i (sg i))).measurable hT)
  exact (withDensity_apply _ mm).symm

theorem rays_radial (C : Colour G c side) (h : S.Discrete) (E : Embedded G c) (n : c.Nodup) (e : Bool) :
    ∀ᵐ p ∂(C.rays h E n e).area, gap G c (footAt G (C.sign e) p) = p.1 := by
  filter_upwards [(C.rays h E n e).strict,(withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_lt measurable_fst ((C.rays h E n e).measurable.comp measurable_snd)))] with p h0 hv
  obtain ⟨_,u,a,_,g⟩ := stop_before h E (C.signs e) h0.le hv
  exact g p.1 h0.le a.le

/-- The normal data of a coloured surface. -/
def Colour.normals (C : Colour G c side) (h : GenusThree S) (hc : c ≠ []) (E : Embedded G c) (n : c.Nodup) (genus count : Bool → ℕ)
    (gb : ∀ e, (h.area G.loops).real {x | side x = e} = 2*Real.pi*((c.length:ℝ)+2*((genus e:ℝ)-count e)))
    (size : ∀ e, 0 < (h.area G.loops).real {x | side x = e}) (single : c.length = 1 → ∀ e, count e = 1)
    (markings : c.length = 1 → ∀ e, genus e = 1 → Nonempty (Short.PrimitivePairs l (c.map l).sum)) :
    Normals l h G c.length (c.map l).sum where
  r := gap G c
  nonneg := gap_nonneg c
  measurable := (gap_cont h.discrete hc).measurable
  side := side
  split := C.split
  genus := genus
  count := count
  gb := gb
  size := size
  single := single
  markings := markings
  rays := C.rays h.discrete E n
  point e := footAt G (C.sign e)
  proj _ := foot_measurable G _
  area := rays_area C h.toClosed hc E n
  radial := rays_radial C h.discrete E n
  domain := C.tame h.discrete hc
  unit := C.unit h.toClosed hc

#print axioms Colour.normals
end
end Klein.Fuchs
