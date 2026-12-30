import HBlendRead
import WCoreAnalytic
import WPointGerm

/-! # Integrability of analytic sections in a measurable moving frame

Read the phase in a single local uniformizing chart. In that chart
the analytic coefficient and the metric are continuous, and the only
remaining factor is the measurable rotation. A finite cover gives
global measurability. Compactness bounds the intrinsic norm.
-/
namespace Bolza.Poincare.Center
open MeasureTheory Filter Topology Tube Metric Set Quasi.Weight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : X → ℂ → X} {c : Centered p} {v : X → ℂ}
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

private theorem radius_positive : 0 < diskRadius := by
  rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)

private theorem patch_measurable
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ g : X → ℂ,
      Measurable g ∧ EqOn v g U) : Measurable v := by
  choose U hu hit g mg eq using h
  have cover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hit x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hu cover
  intro t ht
  have e : v ⁻¹' t = ⋃ x ∈ s, U x ∩ g x ⁻¹' t := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := mem_iUnion.mp (hs (mem_univ y))
      obtain ⟨k,uy⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨x,k,uy,by rw [mem_preimage,← eq x uy]; exact hy⟩
    · intro hy
      obtain ⟨x,_,uy,ey⟩ := mem_iUnion₂.mp hy
      rw [mem_preimage,eq x uy]
      exact ey
  rw [e]
  exact MeasurableSet.biUnion s.countable_toSet (fun x _ => (hu x).measurableSet.inter (mg x ht))

include m in
theorem local_section_measurable
    (a : ∀ x, ∃ S : Set ℂ, IsOpen S ∧ (0:ℂ) ∈ S ∧ S ⊆ ball (0:ℂ) 1 ∧
      ∃ H : ℂ → ℂ, ContinuousOn H S ∧
        ∀ z ∈ S, v (p x z) = express (square c x z) z (H z)) :
    Measurable v := by
  classical
  apply patch_measurable
  intro x
  obtain ⟨e,h₀,eq⟩ := c.op x
  obtain ⟨V,hV,zero,inside,H,hH,value⟩ := a x
  let S := e.source ∩ V
  let U := e.target ∩ e.symm ⁻¹' S
  have hS : IsOpen S := e.open_source.inter hV
  have hx : x ∈ U := by
    have ex : e 0 = x := (congrFun eq 0).trans (c.center x)
    rw [← ex]
    exact ⟨e.map_source h₀,show e.symm (e 0) ∈ S by
      rw [e.left_inv h₀]; exact ⟨h₀,zero⟩⟩
  let D := e.source.piecewise e (fun _ => x)
  have md : Measurable D :=
    e.continuousOn.measurable_piecewise continuousOn_const e.open_source.measurableSet
  have same {z : ℂ} (hz : z ∈ S) : D z = p x z :=
    (piecewise_eq_of_mem _ _ _ hz.1).trans (congrFun eq z)
  have mr : Measurable (S.indicator (phase c x)) := by
    apply measurable_rotation c m hS.measurableSet measurable_id md (phase c x)
      (fun t z => D (z+t))
    · exact Eventually.of_forall fun t => md.comp (measurable_id.add measurable_const)
    · exact fun z hz => inside hz.2
    · intro z hz
      have add : Tendsto (fun t : ℂ => z+t) (𝓝 0) (𝓝 z) := by
        simpa using (continuousAt_id (x:=(0:ℂ))).const_add z
      filter_upwards [add.eventually (hS.mem_nhds hz)] with t ht
      rw [same ht,same hz]
      exact (change c x (inside hz.2)
        (inside ht.2)).symm
  let b := e.target.piecewise e.symm (fun _ => (0 : ℂ))
  have mb : Measurable b :=
    e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  let G := S.piecewise H (fun _ => 0)
  have hc : ContinuousOn H S := hH.mono inter_subset_right
  have mg : Measurable G := hc.measurable_piecewise continuousOn_const hS.measurableSet
  let R := S.indicator (phase c x)
  refine ⟨U,e.isOpen_inter_preimage_symm hS,hx,fun y =>
    express (R (b y) ^ 2) (b y) (G (b y)),?_,?_⟩
  · exact ((mr.comp mb).pow_const 2).mul
      (((measurable_const.sub (mb.norm.pow_const 2)).pow_const 2).smul
        (Complex.continuous_conj.measurable.comp (mg.comp mb)))
  · intro y hy
    have by' : b y = e.symm y := piecewise_eq_of_mem _ _ _ hy.1
    have bs : b y ∈ S := by rw [by']; exact hy.2
    have py : p x (b y) = y := by rw [by',← eq,e.right_inv hy.1]
    have k := value _ bs.2
    rw [py] at k
    dsimp only [R,G]
    rw [indicator_of_mem bs,piecewise_eq_of_mem _ _ _ bs]
    exact k

include m in
theorem section_measurable (a : AnalyticSection p (square c) v) : Measurable v := by
  apply local_section_measurable (c:=c) m
  intro x
  obtain ⟨H,an,_,value⟩ := a x
  refine ⟨ball 0 diskRadius,isOpen_ball,mem_ball_self radius_positive,?_,H,?_,value⟩
  · exact fun _ hz => Quasi.QCenter.small_ball (ball_subset_closedBall hz)
  · exact fun z hz => (an z (ball_subset_closedBall hz)).continuousAt.continuousWithinAt

include m in
theorem section_mem (μ : Measure X) [IsFiniteMeasure μ]
    (a : AnalyticSection p (square c) v) : MemLp v 2 μ := by
  have h : Continuous (fun x => ‖v x‖) := by
    apply c.norm_from_analytic
    intro x
    obtain ⟨H,an,_,e⟩ := a x
    refine ⟨H,an 0 (mem_closedBall_self radius_positive.le),?_⟩
    filter_upwards [ball_mem_nhds (0:ℂ) radius_positive] with z hz
    rw [e z hz,express,norm_mul,square_unit,one_mul,norm_smul,norm_star,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  obtain ⟨r,k⟩ := (isCompact_range h).bddAbove
  exact MemLp.of_bound (section_measurable m a).aestronglyMeasurable r
    (Eventually.of_forall fun x => k (Set.mem_range_self x))

#print axioms local_section_measurable
#print axioms section_measurable
#print axioms section_mem
end
end Bolza.Poincare.Center
