import SixteenNeumann

/-! # Integrating a derivative comparison across a removable singularity

We compare the primitive of D with a continuous barrier B. At a
single interior point c no estimate for the derivative of B is needed.
Monotonicity on the two closed subintervals bridges the point. -/
namespace Bolza.Tube
open Set MeasureTheory
set_option maxHeartbeats 1600000

theorem split_integral {B D : ℝ → ℝ} {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1)
    (cont : Continuous D) (hb : ContinuousOn B (Icc 0 1))
    (le : ∀ x ∈ Icc (0:ℝ) 1, x ≠ c → ∃ b, HasDerivAt B b x ∧ b ≤ D x)
    (ends : B 0 = B 1) : 0 ≤ ∫ x in (0:ℝ)..1, D x := by
  let H : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, D t
  have dh (x : ℝ) : HasDerivAt H (D x) x :=
    intervalIntegral.integral_hasDerivAt_right (cont.intervalIntegrable 0 x)
      cont.stronglyMeasurable.stronglyMeasurableAtFilter cont.continuousAt
  have h : ContinuousOn (fun x => H x - B x) (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr (fun x => (dh x).continuousAt)).continuousOn.sub hb
  have step (u v : ℝ) (a : 0 ≤ u) (b : v ≤ 1) (e : u ≤ v) (n : c ∉ Ioo u v) :
      H u - B u ≤ H v - B v := by
    have sub : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc a b
    have m : MonotoneOn (fun x => H x - B x) (Icc u v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (h.mono sub)
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨_,d,_⟩ := le x (sub (Ioo_subset_Icc_self hx)) (fun eq => n (eq ▸ hx))
        exact ((dh x).sub d).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨_,d,l⟩ := le x (sub (Ioo_subset_Icc_self hx)) (fun eq => n (eq ▸ hx))
        rw [((dh x).sub d).deriv]
        exact sub_nonneg.mpr l
    exact m ⟨le_rfl,e⟩ ⟨e,le_rfl⟩ e
  have l := (step 0 c le_rfl hc.2.le hc.1.le (fun h => lt_irrefl _ h.2)).trans
    (step c 1 hc.1.le le_rfl hc.2.le (fun h => lt_irrefl _ h.1))
  simpa only [H, intervalIntegral.integral_same, ends, sub_le_sub_iff_right] using l

end Bolza.Tube
