import JBasic
import HBlendRead

/-! # Borel coefficients in a measurable choice of frames

Only the norm of a section is intrinsically continuous. To recover
the coefficient on a patch, divide its continuous representative by
the nth power of the transition derivative. The same measurable
rotation used for quadratic differentials works at every weight.
-/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology Set
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {c : Tube.Centered p}
  {n : ℕ} {f : X → ℂ}

theorem Reg.norm_cont (hf : Reg c 0 n f) : Continuous (fun x => ‖f x‖) := by
  apply c.continuous_from_center
  intro x
  have a : Continuous gap := continuous_const.sub (continuous_id.mul Complex.continuous_conj)
  apply (((a.continuousAt.norm.pow n).mul (hf x).continuousAt.norm)).congr
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  have d := norm_ne_zero_iff.mpr (gap_ne (by simpa only [mem_ball,dist_zero_right] using hz))
  simp only [Function.comp_apply,localF,transition,deriv_shift hz,norm_mul,norm_pow,norm_div,
    unit c x hz,div_pow,one_pow,← mul_assoc,mul_one_div,div_self (pow_ne_zero n d),one_mul]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {v : X → ℂ}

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

theorem Reg.measurable (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (hf : Reg c 0 n f) : Measurable f := by
  classical
  apply patch_measurable
  intro x
  obtain ⟨e,h₀,eq⟩ := c.op x
  obtain ⟨V,hv,hV,zero⟩ := _root_.mem_nhds_iff.mp (inter_mem (ball_mem_nhds (0:ℂ) one_pos)
    ((hf x).eventually (by simp)))
  have inside : V ⊆ ball (0:ℂ) 1 := fun _ hz => (hv hz).1
  let H := localF c n f x
  have hH : ContinuousOn H V := fun z hz => (show ContDiffAt ℝ 0 H z from (hv hz).2).continuousAt.continuousWithinAt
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
    G (b y) / (R (b y) / gap (b y)) ^ n,?_,?_⟩
  · have a : Continuous gap := continuous_const.sub (continuous_id.mul Complex.continuous_conj)
    exact (mg.comp mb).div (((mr.comp mb).div (a.measurable.comp mb)).pow_const n)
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
    dsimp only [H,localF,transition]
    rw [deriv_shift hz,py,mul_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ d)]

theorem bounded0 (μ : Measure X) [IsFiniteMeasure μ]
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => p x z))
    (hf : Reg c 0 n f) : MemLp f ⊤ μ := by
  obtain ⟨r,k⟩ := (isCompact_range hf.norm_cont).bddAbove
  exact MemLp.of_bound (hf.measurable meas).aestronglyMeasurable r
    (Eventually.of_forall fun x => k (Set.mem_range_self x))

theorem bounded (μ : Measure X) [IsFiniteMeasure μ]
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => p x z))
    (hf : Reg c 1 n f) : MemLp f ⊤ μ :=
  bounded0 (c:=c) (n:=n) μ meas (fun x => (hf x).of_le (by simp))

#print axioms bounded
end
end Bolza.Crossing.DiskOps
