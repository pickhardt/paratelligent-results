import PeriodRiseLift

/-! Any continuous choice of lifts with the same initial value and
fixed x coordinate gives the same period germ. Compactness supplies
one neighborhood in the parameter for all points on the cycle. -/
namespace Bolza.PC.Cycle
open MeasureTheory Filter Topology Set
noncomputable section
set_option maxHeartbeats 1200000
variable (γ : Cycle) (a : Parameters)

structure LiftGerm where
  lift : ℂ → ℝ → ℂ
  start : ∀ t ∈ Icc (0:ℝ) 1, lift 0 t = γ.y t
  joint : ∀ t ∈ Icc (0:ℝ) 1,
    ContinuousWithinAt (fun w : ℂ × ℝ => lift w.1 w.2)
      {w : ℂ × ℝ | w.2 ∈ Icc (0:ℝ) 1} (0,t)
  equation : ∀ᶠ z : ℂ in 𝓝 0, ∀ t ∈ Icc (0:ℝ) 1,
    lift z t ^ 2 = a.poly z (γ.x t)

def germ : γ.LiftGerm a where
  lift := γ.moving a
  start := fun t _ => γ.moving_zero a t
  joint := fun t ht => ((γ.lift_near a).self_of_nhds.1.joint t ht).continuousWithinAt
  equation := Eventually.of_forall fun z => γ.moving_equation a z

namespace LiftGerm
variable {γ a} (l : γ.LiftGerm a)

theorem unique : ∀ᶠ z : ℂ in 𝓝 0,
    ∀ t ∈ Icc (0:ℝ) 1, l.lift z t = γ.moving a z t := by
  let v (w : ℂ × ℝ) := l.lift w.1 w.2 + γ.moving a w.1 w.2
  let U := {w : ℂ × ℝ | w.2 ∈ Icc (0:ℝ) 1 → v w ≠ 0}
  have key : {(0:ℂ)} ×ˢ Icc (0:ℝ) 1 ⊆ interior U := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    change z = 0 at hz
    subst z
    have b : v (0,t) ≠ 0 := by
      change l.lift 0 t + γ.moving a 0 t ≠ 0
      rw [l.start t ht,γ.moving_zero,← two_mul]
      exact mul_ne_zero (by norm_num) (γ.y_ne t ht)
    have c : ContinuousWithinAt v {w : ℂ × ℝ | w.2 ∈ Icc (0:ℝ) 1} (0,t) :=
      (l.joint t ht).add ((γ.lift_near a).self_of_nhds.1.joint t ht).continuousWithinAt
    exact mem_interior_iff_mem_nhds.mpr (eventually_nhdsWithin_iff.mp
      (c.tendsto.eventually_ne b))
  obtain ⟨s,w,hs,_,z,d,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior key
  filter_upwards [hs.mem_nhds (z (mem_singleton (0:ℂ))), l.equation] with b hb e
  intro t ht
  have ne := interior_subset (h (show (b,t) ∈ s ×ˢ w from ⟨hb,d ht⟩)) ht
  have eq := (e t ht).trans (γ.moving_equation a b t ht).symm
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_right ?_
  intro bad
  exact ne (show l.lift b t + γ.moving a b t = 0 by rw [bad,neg_add_cancel])

theorem integral : ∀ᶠ z : ℂ in 𝓝 0, ∀ j : ℕ,
    (∫ t in Ioc (0:ℝ) 1, deriv γ.x t * (γ.x t ^ j) / l.lift z t) =
      (∫ t in Ioc (0:ℝ) 1, γ.form j 0 t * (1 + z * γ.ratio a t)^(-1/2:ℂ)) := by
  filter_upwards [l.unique] with z hz
  intro j
  rw [← γ.moving_integral]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [hz t (Ioc_subset_Icc_self ht)]

#print axioms integral
end LiftGerm
end
end Bolza.PC.Cycle
