import HFormLocal
import HBlendRead
import WCoreLinear
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The canonical test representative of a disk one-form

For a field smooth in disk coordinates, use the weight-one instance
of the patchwise measurability argument of JAdjBound. A continuous
radial retraction keeps all arguments in the measurable range of
the frames. This changes no germ. The canonical representative has
the same germs by full support of area.
-/
namespace Bolza.Poincare.Center.Probe
open Tube Complex Crossing Filter Topology Metric Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 235000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {p : X → ℂ → X} {c : Centered p} {f v : X → ℂ}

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

private theorem field_measurable (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (hf : ∀ x, ContDiffAt ℝ 2 (diskForm c f x) 0) : Measurable f := by
  classical
  apply patch_measurable
  intro x
  obtain ⟨e,h₀,eq⟩ := c.op x
  obtain ⟨V,hv,hV,zero⟩ := _root_.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:ℂ) one_pos)
    ((hf x).eventually (by norm_num)))
  have inside : V ⊆ ball (0:ℂ) 1 := fun _ hz => (hv hz).1
  let H := diskForm c f x
  have hH : ContinuousOn H V := fun z hz => (show ContDiffAt ℝ 2 H z from (hv hz).2).continuousAt.continuousWithinAt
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
    G (b y) / (R (b y) / gap (b y)),?_,?_⟩
  · have a : Continuous gap := continuous_const.sub (continuous_id.mul Complex.continuous_conj)
    exact (mg.comp mb).div ((mr.comp mb).div (a.measurable.comp mb))
  · intro y hy
    have by' : b y = e.symm y := piecewise_eq_of_mem _ _ _ hy.1
    have bs : b y ∈ S := by rw [by']; exact hy.2
    have py : p x (b y) = y := by rw [by',← eq,e.right_inv hy.1]
    have hz := inside bs.2
    dsimp only [R,G]
    rw [indicator_of_mem bs,piecewise_eq_of_mem _ _ _ bs]
    have d : phase c x (b y) / gap (b y) ≠ 0 :=
      div_ne_zero (norm_ne_zero_iff.mp ((unit c x hz).trans_ne one_ne_zero))
        (gap_ne (by simpa only [mem_ball,dist_zero_right] using hz))
    dsimp only [H,diskForm,transition]
    rw [deriv_shift hz,py,mul_comm,mul_div_cancel_right₀ _ d]

private theorem retraction {r : ℝ} (hr : 0 < r) :
    ∃ P : ℂ → ℂ, Continuous P ∧ (∀ z, P z ∈ closedBall (0:ℂ) r) ∧ P =ᶠ[𝓝 0] id := by
  let P := fun z : ℂ => (r / max r ‖z‖) • z
  have hp (z : ℂ) : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
  refine ⟨P,(continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (hp z).ne')).smul continuous_id,?_,?_⟩
  · intro z
    rw [mem_closedBall,dist_zero_right]
    dsimp only [P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr (hp z))]
    calc
      _ ≤ (r / max r ‖z‖) * max r ‖z‖ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hr (hp z)).le
      _ = r := div_mul_cancel₀ _ (hp z).ne'
  · filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
    rw [mem_ball,dist_zero_right] at hz
    simp [P,max_eq_left hz.le,hr.ne']

private theorem as_test (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (h : ∀ x, ContDiffAt ℝ 2 (diskForm c f x) 0) :
    ∃ F : forms c, ∀ x, F.val x =ᶠ[𝓝 0] diskForm c f x := by
  have mf := field_measurable m h
  have near : ∀ᶠ z in 𝓝 (0:ℂ), z ∈ ball (0:ℂ) 1 ∧ Measurable fun x => diskForm c f x z := by
    filter_upwards [m, phase_measurable c m,ball_mem_nhds (0:ℂ) one_pos] with z a b d
    simp only [diskForm,transition,deriv_shift d]
    exact ⟨d,(b.div_const _).mul (mf.comp a)⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨P,cp,inside,eq⟩ := retraction (half_pos hr)
  have good (z : ℂ) : P z ∈ ball (0:ℂ) 1 ∧ Measurable fun x => diskForm c f x (P z) :=
    sub (closedBall_subset_ball (half_lt_self hr) (inside z))
  let F := fun x z => diskForm c f x (P z)
  have germ (x : X) : F x =ᶠ[𝓝 0] diskForm c f x := by
    filter_upwards [eq] with z hz
    exact congrArg (diskForm c f x) hz
  have cont (x : X) : Continuous (F x) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz := (good z).1
    let T := transition c x (P z)
    have ht : AnalyticAt ℂ T (P z) :=
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (shift_denom hz hz))
    have a : ContinuousAt (diskForm c f (p x (P z))) (T (P z)) := by
      rw [show T (P z) = 0 from shift_zero _ _]
      exact (h _).continuousAt
    apply ContinuousAt.comp (f:=P) (g:=diskForm c f x) (x:=z) _ cp.continuousAt
    apply (ht.deriv.continuousAt.mul (a.comp ht.continuousAt)).congr
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (diskForm_change c f x hz hw).symm
  have joint : Measurable (Function.uncurry F) := by
    apply measurable_swap_iff.mp
    exact measurable_uncurry_of_continuous_of_measurable
      (u:=fun z x => F x z) cont (fun z => (good z).2)
  have k : Tensor c 1 F := by
    intro x
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos,(germ x).eventually_nhds] with z hz g
    have a : Tendsto (transition c x z) (𝓝 z) (𝓝 0) := by
      simpa only [transition,shift_zero] using (transition_diff c x hz hz).continuousAt.tendsto
    filter_upwards [g,a.eventually (germ (p x z)),isOpen_ball.mem_nhds hz] with w l r hw
    rw [pow_one,l,r,diskForm_change c f x hz hw]
  exact ⟨⟨F,show Test c F from ⟨fun x => (h x).congr_of_eventuallyEq (germ x),k,joint⟩⟩,germ⟩

variable {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

omit [BorelSpace X] in
private theorem zero_field (F : forms c) (e : evaluate c μ F = 0) :
    ∀ x, F.val x 0 = 0 := by
  have test : Test c F.val := F.property
  have hc : Continuous (fun x => ‖F.val x 0‖) := by
    apply Test.magnitude c (fun x => (test.smooth x).continuousAt) (n:=1)
    intro x
    filter_upwards [test.compatible x] with z hz
    have t : transition c x z z = 0 := shift_zero _ _
    simpa only [t] using hz.self_of_nhds
  have he := centerValue_ae c μ F
  change centerValue c μ F = 0 at e
  rw [e] at he
  have zero : (fun x => ‖F.val x 0‖) =ᵐ[μ] fun _ => (0:ℝ) := by
    filter_upwards [he,Lp.coeFn_zero ℂ 2 μ] with x h z
    rw [z] at h
    simp only [norm_eq_zero]
    exact (div_eq_zero_iff.mp h.symm).resolve_right (by norm_num)
  intro x
  exact norm_eq_zero.mp (congrFun (Measure.eq_of_ae_eq zero hc continuous_const) x)

theorem as_canonical (s : Stokes c μ)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (h : ∀ x, ContDiffAt ℝ 2 (diskForm c f x) 0) :
    ∃ t : ((canonical c μ).core s).diskTests.tests,
      ∀ x, ((canonical c μ).core s).diskTests.chart t x =ᶠ[𝓝 0] diskForm c f x := by
  obtain ⟨F,eq⟩ := as_test m h
  let t : domain c μ := ⟨evaluate c μ F,LinearMap.mem_range_self _ _⟩
  let G := lift c μ t
  have test : Test c G.val := G.property
  have hG : evaluate c μ G = evaluate c μ F := eval_lift c μ t
  have e (x) : G.val x 0 = F.val x 0 := by
    have a := zero_field (μ:=μ) (G-F) (by rw [map_sub,hG,sub_self]) x
    exact sub_eq_zero.mp a
  refine ⟨t,fun x => ?_⟩
  change G.val x =ᶠ[𝓝 0] diskForm c f x
  filter_upwards [test.compatible x] with z hz
  have d : transition c x z z = 0 := shift_zero _ _
  have a : G.val x z = deriv (transition c x z) z ^ 1 *
      G.val (p x z) (transition c x z z) := hz.self_of_nhds
  rw [a,pow_one,d,e,(eq (p x z)).self_of_nhds,diskForm_zero,diskForm]

#print axioms as_canonical
end
end Bolza.Poincare.Center.Probe
