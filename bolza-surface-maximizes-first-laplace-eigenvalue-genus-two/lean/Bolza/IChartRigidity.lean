import HSheetScale
import WPointGerm
import IChartSchwarz

/-! # Holomorphic involutions in centered hyperbolic coordinates

Recenter the source disk at z and the target disk at its image. The
ordinary derivative of each recentering has norm (1 − |z|²)⁻¹ at z.
Consequently the intrinsic derivative is continuous globally, even
though no continuous choice of tangent frames is available.
-/
namespace Bolza.Crossing.DiskMap
open Filter Topology Metric Set Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)
    {m : X → X} {f : X → ℂ → ℂ}
    (a : ∀ x, AnalyticAt ℂ (f x) 0) (b : ∀ x, f x 0 = 0)
    (lift : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = p (m x) (f x z))

include c a b lift

theorem scale (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv (f (p x z)) 0‖ =
      ‖deriv (f x) z‖ * (1 - ‖z‖^2) / (1 - ‖f x z‖^2) := by
  have inside : ∀ᶠ z in 𝓝 (0:ℂ), f x z ∈ ball (0:ℂ) 1 :=
    (a x).continuousAt (isOpen_ball.mem_nhds (by rw [b]; exact mem_ball_self one_pos))
  filter_upwards [(a x).eventually_analyticAt,inside,(lift x).eventually_nhds,
    ball_mem_nhds (0:ℂ) one_pos] with z az u k h
  obtain ⟨r,_,j⟩ := c.move x z h
  let T := shift z r
  have d : DifferentiableAt ℂ T z := shift_diff h _
  have e : T z = 0 := shift_zero _ _
  have l : Tendsto T (𝓝 z) (𝓝 0) := by simpa only [e] using d.continuousAt.tendsto
  have w : ∀ᶠ v in 𝓝 z, p (p x z) (T v) = p x v := by
    filter_upwards [isOpen_ball.mem_nhds h] with v hv
    exact j v hv
  have dt := Sheet.germ_scale c (x:=x) (Z:=id) h differentiableAt_id d e w
  have af : DifferentiableAt ℂ (f (p x z)) (T z) := by rw [e]; exact (a _).differentiableAt
  have df := Sheet.germ_scale c (x:=m x) (Z:=f x) u az.differentiableAt
    (af.comp z d) (show (f (p x z) ∘ T) z = 0 by rw [Function.comp_apply,e,b]) (by
      rw [← k.self_of_nhds]
      filter_upwards [l.eventually (lift (p x z)),w,k] with v M W K
      rw [Function.comp_apply,← M,W,K])
  rw [deriv_comp z af d,e,norm_mul,dt,(hasDerivAt_id z).deriv,norm_one] at df
  have pos : 0 < 1 - ‖z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _)
    (show ‖z‖ < 1 by simpa using h) (by decide : 2 ≠ 0))
  rw [← mul_div_assoc,mul_one] at df
  rw [(div_eq_iff pos.ne').mp df]
  ring

theorem continuity : Continuous (fun x => ‖deriv (f x) 0‖) := by
  apply c.continuous_from_center
  intro x
  have nz : 1 - ‖f x 0‖^2 ≠ (0:ℝ) := by simp [b]
  have v : ContinuousAt (fun z : ℂ => 1 - ‖z‖^2) 0 := by fun_prop
  have g := ((a x).deriv.continuousAt.norm.mul v).div
    (continuousAt_const.sub ((a x).continuousAt.norm.pow 2)) nz
  exact g.congr (EventuallyEq.symm (scale c a b lift x))

variable [CompactSpace X]

theorem contract (x : X) : ‖deriv (f x) 0‖ ≤ 1 := by
  obtain ⟨y,_,maximal⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩
    (continuity c a b lift).continuousOn
  refine le_trans (show ‖deriv (f x) 0‖ ≤ ‖deriv (f y) 0‖ from maximal (mem_univ x)) ?_
  apply control (a y) (b y)
  have m : ∀ᶠ z in 𝓝 (0:ℂ), ‖f y z‖ < 1 :=
    (a y).continuousAt.norm.eventually (gt_mem_nhds (by simp [b]))
  filter_upwards [scale c a b lift y,m] with z k n
  have h : ‖deriv (f (p y z)) 0‖ ≤ ‖deriv (f y) 0‖ := maximal (mem_univ (p y z))
  rw [k] at h
  exact (div_le_iff₀ (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) n (by decide : 2 ≠ 0)))).mp h

variable {n : X → X} {g : X → ℂ → ℂ}
    (d : ∀ x, AnalyticAt ℂ (g x) 0) (e : ∀ x, g x 0 = 0)
    (back : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), n (p x z) = p (n x) (g x z))

include d e back in
theorem unitary (inv : Function.LeftInverse n m) (x : X) : ‖deriv (f x) 0‖ = 1 := by
  obtain ⟨E,eo,eq⟩ := c.op x
  have I : InjOn (p x) E.source := eq ▸ E.injOn
  have L : Tendsto (f x) (𝓝 0) (𝓝 0) := by simpa only [b] using (a x).continuousAt.tendsto
  have K : Tendsto (g (m x)) (𝓝 0) (𝓝 0) := by simpa only [e] using (d _).continuousAt.tendsto
  have h : g (m x) ∘ f x =ᶠ[𝓝 0] id := by
    have v := E.open_source.mem_nhds eo
    filter_upwards [(K.comp L) v,v,lift x,L.eventually (back (m x))] with z u w i j
    apply I u w
    rw [inv x,← i,inv _] at j
    exact j.symm
  have y : DifferentiableAt ℂ (g (m x)) (f x 0) := by rw [b]; exact (d _).differentiableAt
  have q := h.deriv_eq
  rw [deriv_comp 0 y (a x).differentiableAt,b,(hasDerivAt_id (0:ℂ)).deriv] at q
  have t := congrArg norm q
  rw [norm_mul,norm_one] at t
  refine le_antisymm (contract c a b lift x) ?_
  calc
    _ = _ := t.symm
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (contract c d e back (m x))

include d e back in
theorem rotation_of_left (inv : Function.LeftInverse n m) (x : X) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = p (m x) (r*z) := by
  have h := unitary c a b lift d e back inv x
  have k : ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv (f x) z‖ * (1-‖z‖^2) ≤ 1-‖f x z‖^2 := by
    have m : ∀ᶠ z in 𝓝 (0:ℂ), ‖f x z‖ < 1 :=
      (a x).continuousAt.norm.eventually (gt_mem_nhds (by simp [b]))
    filter_upwards [scale c a b lift x,m] with z q n
    have r := contract c a b lift (p x z)
    rw [q] at r
    exact (div_le_one (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) n (by decide : 2 ≠ 0)))).mp r
  refine ⟨_,h,?_⟩
  filter_upwards [lift x,rotate (a x) (b x) h k] with z e i
  rw [e,i]

theorem rotation (inv : Function.Involutive m) (x : X) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = p (m x) (r*z) :=
  rotation_of_left c a b lift a b lift inv x

#print axioms rotation
end
end Bolza.Crossing.DiskMap
