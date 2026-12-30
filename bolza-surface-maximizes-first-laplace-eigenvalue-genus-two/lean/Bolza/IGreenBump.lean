import IGreenCenter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Smooth cutoffs in centered disks

A radial bump on a small injective disk is extended by zero to the
surface. At each point of its support the reciprocal change of
coordinate is a rational function regular near the new origin.
-/
namespace Bolza.Poincare.Center.Disks
open Complex Filter Topology Metric Tube Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)

include c in
private theorem undo {x : X} {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ∃ g : ℂ → ℂ, ContDiffAt ℝ 1 g 0 ∧ g 0 = z ∧
      ∀ᶠ w in 𝓝 (0:ℂ), p x (g w) = p (p x z) w := by
  let r := phase c x z
  have r0 : r ≠ 0 := norm_ne_zero_iff.mp ((unit c x hz).trans_ne one_ne_zero)
  let g := fun w : ℂ => (z*r + w) / (r + star z * w)
  have e : g 0 = z := by simp [g,mul_div_cancel_right₀ _ r0]
  have k : ContDiffAt ℂ 1 (fun w : ℂ => r + star z * w) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have n : r + star z * (0:ℂ) ≠ 0 := by simpa using r0
  have t : ContDiffAt ℂ 1 (fun w : ℂ => z*r + w) 0 := contDiffAt_const.add contDiffAt_id
  have d : ContDiffAt ℝ 1 g 0 := (t.div k n).restrict_scalars ℝ
  have m : ∀ᶠ w in 𝓝 (0:ℂ), g w ∈ ball (0:ℂ) 1 :=
    d.continuousAt.preimage_mem_nhds (by rw [e]; exact isOpen_ball.mem_nhds hz)
  refine ⟨g,d,e,?_⟩
  filter_upwards [m,k.continuousAt.eventually_ne n] with w hw a
  have i : transition c x z (g w) = w := by
    have b := shift_denom hz hw
    change r * ((g w - z) / (1 - star z * g w)) = w
    rw [← mul_div_assoc,div_eq_iff b]
    change r + star z * w ≠ 0 at a
    unfold g
    simp only [Complex.star_def] at a ⊢
    field_simp
    ring
  exact (change c x hz hw).symm.trans (congrArg (p (p x z)) i)

variable [T2Space X]

include c in
theorem cutoff (x : X) :
    ∃ (b : X → ℂ) (r R : ℝ), 0 < r ∧ r < R ∧ R < 1 ∧
      InjOn (p x) (closedBall 0 R) ∧
      (∀ y, ContDiffAt ℝ 1 (b ∘ p y) 0) ∧
      (∀ᶠ y in 𝓝 x, b y = 1) ∧
      ∀ y, y ∉ p x '' closedBall 0 r → b y = 0 := by
  obtain ⟨e,o,k⟩ := c.op x
  obtain ⟨s,hs,sub⟩ := nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds o)
  let R := min s (1/2)
  have pR : 0 < R := lt_min hs (by norm_num)
  have hR : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let r := R/2
  have pr : 0 < r := half_pos pR
  have hr : r < R := half_lt_self pR
  have E : closedBall (0:ℂ) R ⊆ e.source :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans sub
  have A : closedBall (0:ℂ) r ⊆ e.source :=
    (closedBall_subset_closedBall hr.le).trans E
  have inj : InjOn (p x) (closedBall 0 R) := by
    rw [← k]
    exact e.injOn.mono E
  have cs : IsClosed (p x '' closedBall 0 r) := by
    rw [← k]
    exact ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono A)).isClosed
  let d : ContDiffBump (0:ℂ) := ⟨r/2,r,half_pos pr,half_lt_self pr⟩
  let b := e.target.indicator (fun y => (d (e.symm y):ℂ))
  have read {z : ℂ} (hz : z ∈ e.source) : b (p x z) = (d z : ℂ) := by
    rw [← k]
    simp only [b,indicator_of_mem (e.map_source hz),e.left_inv hz]
  have support : ∀ y, y ∉ p x '' closedBall 0 r → b y = 0 := by
    intro y hy
    by_cases a : y ∈ e.target
    · have u : e.symm y ∉ closedBall (0:ℂ) r := by
        intro hw
        exact hy ⟨_,hw,by rw [← k,e.right_inv a]⟩
      have le : d.rOut ≤ dist (e.symm y) 0 := le_of_not_ge fun q => u (mem_closedBall.mpr q)
      simp only [b,indicator_of_mem a,d.zero_of_le_dist le,ofReal_zero]
    · exact indicator_of_not_mem a _
  refine ⟨b,r,R,pr,hr,hR,inj,?_,?_,support⟩
  · intro y
    by_cases hy : y ∈ p x '' closedBall 0 r
    · obtain ⟨z,hz,rfl⟩ := hy
      obtain ⟨g,dg,g0,q⟩ := undo c (x:=x) (closedBall_subset_ball (hr.trans hR) hz)
      have a : ∀ᶠ w in 𝓝 (0:ℂ), g w ∈ e.source :=
        dg.continuousAt.preimage_mem_nhds (by rw [g0]; exact e.open_source.mem_nhds (A hz))
      apply (ofRealCLM.contDiff.contDiffAt.comp 0 (d.contDiffAt.comp 0 dg)).congr_of_eventuallyEq
      filter_upwards [q,a] with w hw ha
      simp only [Function.comp_apply,← hw,read ha]
      rfl
    · obtain ⟨e',o',k'⟩ := c.op y
      have t : ContinuousAt (p y) 0 := k' ▸ e'.continuousAt o'
      have u : ∀ᶠ w in 𝓝 (0:ℂ), p y w ∈ (p x '' closedBall (0:ℂ) r)ᶜ :=
        t.preimage_mem_nhds (by rw [c.center]; exact cs.isOpen_compl.mem_nhds hy)
      apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      filter_upwards [u] with w hw
      exact support _ hw
  · have t : x ∈ e.target := by
      have h := e.map_source o
      rwa [k,c.center] at h
    have v : e.symm x = 0 := by
      have h := e.left_inv o
      rwa [k,c.center] at h
    have a : ∀ᶠ y in 𝓝 x, e.symm y ∈ ball (0:ℂ) d.rIn :=
      (e.symm.continuousAt t).preimage_mem_nhds (by rw [v]; exact ball_mem_nhds _ d.rIn_pos)
    filter_upwards [a,e.open_target.mem_nhds t] with y hy h
    simp only [b,indicator_of_mem h,d.one_of_mem_closedBall
      (ball_subset_closedBall hy),ofReal_one]

#print axioms cutoff
end
end Bolza.Poincare.Center.Disks
