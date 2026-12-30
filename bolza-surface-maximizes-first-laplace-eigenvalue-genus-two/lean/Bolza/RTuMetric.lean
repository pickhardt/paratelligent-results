import IChartContinuation

/-! # The disk Schwarz lemma between distinct centered atlases

Measure the derivative of a local lift using its source and target
disk metrics. Its norm has a global maximum on the source. Applying
the sharp local Schwarz inequality at that maximum gives contraction.
A holomorphic left inverse forces equality. Analytic continuation then
extends the rotation from the germ to the whole centered disk. -/
namespace Bolza.Crossing.TwoDisks
open Filter Topology Metric Set Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

section
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)
    {Y : Type} [TopologicalSpace Y] {P : Y → ℂ → Y} (C : Centered P)
    {m : X → Y} {f : X → ℂ → ℂ}
    (a : ∀ x, AnalyticAt ℂ (f x) 0) (b : ∀ x, f x 0 = 0)
    (lift : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = P (m x) (f x z))

include c C a b lift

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
  have df := Sheet.germ_scale C (x:=m x) (Z:=f x) u az.differentiableAt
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
  exact g.congr (EventuallyEq.symm (scale c C a b lift x))

variable [CompactSpace X]

theorem contract (x : X) : ‖deriv (f x) 0‖ ≤ 1 := by
  obtain ⟨y,_,maximal⟩ := isCompact_univ.exists_isMaxOn ⟨x,mem_univ _⟩
    (continuity c C a b lift).continuousOn
  refine le_trans (show ‖deriv (f x) 0‖ ≤ ‖deriv (f y) 0‖ from maximal (mem_univ x)) ?_
  apply DiskMap.control (a y) (b y)
  have m : ∀ᶠ z in 𝓝 (0:ℂ), ‖f y z‖ < 1 :=
    (a y).continuousAt.norm.eventually (gt_mem_nhds (by simp [b]))
  filter_upwards [scale c C a b lift y,m] with z k n
  have h : ‖deriv (f (p y z)) 0‖ ≤ ‖deriv (f y) 0‖ := maximal (mem_univ (p y z))
  rw [k] at h
  exact (div_le_iff₀ (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) n (by decide : 2 ≠ 0)))).mp h

variable [CompactSpace Y] {n : Y → X} {g : Y → ℂ → ℂ}
    (d : ∀ x, AnalyticAt ℂ (g x) 0) (e : ∀ x, g x 0 = 0)
    (back : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), n (P x z) = p (n x) (g x z))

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
  refine le_antisymm (contract c C a b lift x) ?_
  calc
    _ = _ := t.symm
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (contract C c d e back (m x))

include d e back in
theorem rotation_of_left (inv : Function.LeftInverse n m) (x : X) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = P (m x) (r*z) := by
  have h := unitary c C a b lift d e back inv x
  have k : ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv (f x) z‖ * (1-‖z‖^2) ≤ 1-‖f x z‖^2 := by
    have m : ∀ᶠ z in 𝓝 (0:ℂ), ‖f x z‖ < 1 :=
      (a x).continuousAt.norm.eventually (gt_mem_nhds (by simp [b]))
    filter_upwards [scale c C a b lift x,m] with z q n
    have r := contract c C a b lift (p x z)
    rw [q] at r
    exact (div_le_one (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) n (by decide : 2 ≠ 0)))).mp r
  refine ⟨_,h,?_⟩
  filter_upwards [lift x,DiskMap.rotate (a x) (b x) h k] with z e i
  rw [e,i]

end

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Centered p)
variable {Y : Type} [TopologicalSpace Y] {P : Y → ℂ → Y} (C : Centered P)

def Lifts (p : X → ℂ → X) (P : Y → ℂ → Y) (m : X → Y) : Prop :=
  ∀ x, ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), m (p x z) = P (m x) (f z)

include c C in
theorem global [CompactSpace X] [CompactSpace Y] [T2Space Y]
    {m : X → Y} {n : Y → X} (l : Lifts p P m)
    (b : Lifts P p n) (h : Function.LeftInverse n m) (x : X) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1, m (p x z) = P (m x) (r*z) := by
  choose f F f0 k using l
  choose g G g0 q using b
  obtain ⟨r,u,v⟩ := rotation_of_left c C F f0 k G g0 q h x
  refine ⟨r,u,DiskMap.coincide C (F := fun z => m (p x z)) (G := fun z => P (m x) (r*z)) ?_ ?_ v⟩
  · intro t ht
    obtain ⟨a,A,i,j⟩ := DiskMap.shifted c x ht
    have J : Tendsto a (𝓝 t) (𝓝 0) := by simpa only [i] using A.continuousAt.tendsto
    refine ⟨f (p x t) ∘ a,(show AnalyticAt ℂ (f (p x t)) (a t) by rw [i]; exact F _).comp A,
      by rw [Function.comp_apply,i,f0],?_⟩
    filter_upwards [j,J.eventually (k (p x t))] with z b s
    rw [b,Function.comp_apply,s]
  · intro t ht
    have rt : r*t ∈ ball (0:ℂ) 1 := by simpa [mem_ball,norm_mul,u] using ht
    obtain ⟨a,A,i,j⟩ := DiskMap.shifted C (m x) rt
    have B : AnalyticAt ℂ (fun z => r*z) t := by fun_prop
    exact ⟨_,A.comp B,i,B.continuousAt.eventually j⟩

#print axioms global
end
end Bolza.Crossing.TwoDisks
