import NSmoothCore
import JMixed
import JAdjBound

/-! # Multiplication of weak one-forms by holomorphic one-forms

Contraction with a smooth holomorphic one-form sends every test in the
smooth quadratic problem to a smooth scalar. The raising rule for a
contraction converts the scalar weak equation to the quadratic one.
-/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology Lowering
open scoped ContDiff ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} {μ : Measure X} [IsFiniteMeasure μ]
    (s : Stokes c μ) (a : X → ℂ) (ha : Reg c ∞ 1 a) (hl : L c 1 a = 0)
    (ma : Measurable a)

include ha hl in
theorem smooth_contraction (t : ((smoothCanonical c μ).core s).tests) :
    ∃ g : X → ℂ, Reg c ∞ 0 g ∧ ∀ x, R c 0 g x =
      D (-I) (((smoothCanonical c μ).core s).chart t x) 0 * star (a x) := by
  let d := (smoothCanonical c μ).core s
  let F := fun x => d.chart t x 0
  have eq (x : X) : d.chart t x =ᶠ[𝓝 0] localF c 1 F x := (d.form t).change x
  have hF : Reg c ∞ 1 F := fun x =>
    (smooth_chart c μ t x).congr_of_eventuallyEq (eq x).symm
  refine ⟨F * star a,Reg.mixed (n:=0) hF ha,fun x => ?_⟩
  rw [R_mixed (n:=0) hF ha hl,Pi.mul_apply,Pi.star_apply,R]
  unfold D
  rw [← (eq x).fderiv_eq]

include ha hl ma in
theorem weak_product_smooth (f : Lp ℂ 2 μ)
    (h : ∀ g : X → ℂ, Reg c ∞ 0 g → (∫ x, star (f x) * R c 0 g x ∂μ) = 0) :
    ∃ u : Lp ℂ 2 μ, u ∈ ((smoothCanonical c μ).core s).diskTests.toLowering.harmonic ∧
      (u : X → ℂ) =ᵐ[μ] fun x => star (f x * a x) := by
  let d := (smoothCanonical c μ).core s
  have hc : Reg c 0 1 a := fun x => (ha x).of_le (by simp)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.norm_cont.continuousOn
  have hm : MemLp a ⊤ μ := by
    apply MemLp.of_bound ma.aestronglyMeasurable C
    exact Eventually.of_forall fun x => by simpa using hC x (Set.mem_univ x)
  have hf : MemLp (fun x => f x * a x) 2 μ := hm.mul' (Lp.memLp f)
  have hu : MemLp (fun x => star (f x * a x)) 2 μ :=
    hf.congr_norm (continuous_star.comp_aestronglyMeasurable hf.aestronglyMeasurable) (Eventually.of_forall fun x => by simp)
  let u := hu.toLp _
  refine ⟨u,?_,hu.coeFn_toLp⟩
  rw [Lowering.harmonic_iff]
  intro t
  change ⟪u,d.diskTests.adjValue t⟫_ℝ = ⟪(0 : Lp ℂ 2 μ),(t : Lp ℂ 2 μ)⟫_ℝ
  rw [inner_zero_left,real_inner_comm]
  suffices z : ⟪d.diskTests.adjValue t,u⟫_ℂ = 0 by
    rw [L2.inner_def] at z ⊢
    have eq := integral_re (L2.integrable_inner (𝕜:=ℂ) (d.diskTests.adjValue t) u)
    rw [z] at eq
    refine Eq.trans ?_ (eq.trans (by simp))
    apply integral_congr_ae
    filter_upwards with x
    exact real_inner_eq_re_inner ℂ (d.diskTests.adjValue t x) (u x)
  obtain ⟨g,r,eq⟩ := smooth_contraction s a ha hl t
  rw [L2.inner_def]
  calc
    _ = ∫ x, (star (f x) * R c 0 g x) * (-(1/4) : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [d.diskTests.adjValue_ae t,hu.coeFn_toLp] with x ht hx
      change ⟪d.diskTests.adjValue t x,u x⟫_ℂ = _
      rw [ht,show u x = _ from hx,eq,RCLike.inner_apply']
      change star (raised (d.chart t x)) * star (f x * a x) = _
      rw [raised,star_star,star_mul',adj2,show connection 0 = 0 by simp [connection]]
      ring
    _ = 0 := by rw [integral_mul_const,h g r,zero_mul]

#print axioms smooth_contraction
#print axioms weak_product_smooth
end
end Bolza.Crossing.DiskOps
