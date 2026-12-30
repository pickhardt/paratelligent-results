import NaturalBase

/-! Regular loops lift to smooth affine parametrizations.
The given y coordinate need only be continuous on the closed interval.
Off that interval the arc uses the analytic sheet at the corresponding
endpoint, so the chain rule applies at both endpoints. -/
namespace Bolza.Geo.Natural
open PC PC.MarkedCycles MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
namespace Lift
variable (q : Quintic) (x y : ℝ → ℂ)

def root (t : ℝ) (z : ℂ) := y t * (q.f z / q.f (x t)) ^ (1/2:ℂ)
def chart (t : ℝ) (z : ℂ) := q.aff (z,root q x y t z)
def arc (s : ℝ) := if s < 0 then chart q x y 0 (x s)
  else if 1 < s then chart q x y 1 (x s) else q.aff (x s,y s)

theorem arc_in (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : arc q x y s = q.aff (x s,y s) :=
  by rw [arc,if_neg (not_lt.mpr hs.1),if_neg (not_lt.mpr hs.2)]

variable {q x y} (reg : RegularLoop q.f x y) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
include reg ht

theorem sheet : AnalyticAt ℂ (root q x y t) (x t) ∧
    root q x y t (x t) = y t ∧ ∀ z, root q x y t z ^ 2 = q.f z := by
  have ne : q.f (x t) ≠ 0 := (reg.onCurve _ ht) ▸ pow_ne_zero 2 (reg.nonzero _ ht)
  have an : AnalyticAt ℂ q.f (x t) := by
    obtain ⟨a,b,c,d,e,E⟩ := q.monic
    rw [funext E]
    fun_prop
  have a : DifferentiableOn ℂ (fun z : ℂ => z^(1/2:ℂ)) Complex.slitPlane :=
    fun _ h => (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt.differentiableAt.differentiableWithinAt
  have s : q.f (x t)/q.f (x t) ∈ Complex.slitPlane := by
    rw [div_self ne]
    exact Complex.one_mem_slitPlane
  refine ⟨analyticAt_const.mul ((a.analyticAt (Complex.isOpen_slitPlane.mem_nhds s)).comp
    (f := fun z => q.f z / q.f (x t)) (x := x t) (an.fun_div analyticAt_const ne)),?_,?_⟩
  · simp [root,div_self ne]
  · intro z
    unfold root
    rw [mul_pow,reg.onCurve _ ht,← Complex.cpow_nat_mul,
      show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one,mul_div_cancel₀ _ ne]

theorem param : Param (chart q x y t) (x t) := by
  obtain ⟨a,_,e⟩ := sheet reg t ht
  exact ⟨false,id,root q x y t,contDiffAt_id,a.contDiffAt.restrict_scalars ℝ,
    Eventually.of_forall (fun z => ⟨e z,rfl⟩)⟩

theorem same : arc q x y =ᶠ[𝓝 t] chart q x y t ∘ x := by
  obtain ⟨a,h,e⟩ := sheet reg t ht
  have c : ContinuousAt (root q x y t ∘ x) t := a.continuousAt.comp (reg.diff _ ht).continuousAt
  have ne : y t + (root q x y t ∘ x) t ≠ 0 := by
    rw [Function.comp_apply,h,← two_mul]
    exact mul_ne_zero two_ne_zero (reg.nonzero _ ht)
  have same : ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, y s = root q x y t (x s) := by
    filter_upwards [self_mem_nhdsWithin,
      ((reg.lift t ht).add c.continuousWithinAt).eventually_ne ne] with s hs hs'
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (y s + root q x y t (x s)) *
      (y s - root q x y t (x s)) = 0 by rw [← sq_sub_sq,reg.onCurve s hs,e,sub_self])).resolve_left hs')
  have left : ∀ᶠ s in 𝓝 t, s < 0 → t = 0 := by
    rcases ht.1.eq_or_lt with h|h
    · exact Eventually.of_forall (fun _ _ => h.symm)
    · filter_upwards [lt_mem_nhds h] with s hs using fun e => (not_lt.mpr hs.le e).elim
  have right : ∀ᶠ s in 𝓝 t, 1 < s → t = 1 := by
    rcases ht.2.eq_or_lt with h|h
    · exact Eventually.of_forall (fun _ _ => h)
    · filter_upwards [gt_mem_nhds h] with s hs using fun e => (not_lt.mpr hs.le e).elim
  filter_upwards [left,right,eventually_nhdsWithin_iff.mp same] with s l r he
  rw [arc,Function.comp_apply]
  split
  · next k => rw [l k]
  · next k =>
    split
    · next j => rw [r j]
    · next j => rw [he ⟨not_lt.mp k,not_lt.mp j⟩]; rfl

omit ht in
theorem isArc : Arc (arc q x y) :=
  fun s hs => ⟨chart q x y s,x,param reg s hs,reg.diff,reg.smooth,same reg s hs⟩

#print axioms isArc
end Lift
end
end Bolza.Geo.Natural
