import BPicone
import BMode

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

structure Wave (L : ℝ) (w : ℝ → ℝ) where
  Y : ℝ → ℝ
  P : ℝ → ℝ
  cy : Continuous Y
  cp : Continuous P
  ode : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt Y (P x / w x) x
  flux : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt P (-L * (Y x * w x)) x
  left : P 0 = 0
  right : P 1 = 0
  z : ℝ
  inner : z ∈ Ioo (0:ℝ) 1
  vanish : Y z = 0
  simple : P z ≠ 0
  only : ∀ t ∈ Icc (0:ℝ) 1, t ≠ z → Y t ≠ 0

variable {L : ℝ} {w : ℝ → ℝ} (a : Wave L w)

theorem Wave.picone (c : Continuous w) (pos : ∀ t, 0 < w t)
    {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (gc : Continuous g) (e : f a.z = 0) :
    0 ≤ ∫ t in (0:ℝ)..1, (g t^2 - L*f t^2)*w t := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  let H := fun t => (g t^2 - L*f t^2)*w t
  have hc : Continuous H := ((gc.pow 2).sub (continuous_const.mul (cf.pow 2))).mul c
  let D := fun x => (∫ t in (0:ℝ)..x, H t) - boundary a.P f a.Y x
  have dc : ContinuousOn D (Icc (0:ℝ) 1) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply (primitive_deriv hc t).continuousAt.sub
    by_cases h : t = a.z
    · subst t
      exact removable a.cp (d _) (a.ode _ ht) e a.vanish (div_ne_zero a.simple (pos _).ne')
    · exact (a.cp.continuousAt.mul cf.continuousAt).mul
        (cf.continuousAt.div a.cy.continuousAt (a.only t ht h))
  have mono (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1) (hz : v ≤ a.z ∨ a.z ≤ u) :
      MonotoneOn D (Icc u v) := by
    have sub : Icc u v ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hu hv
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) (dc.mono sub)
      (f' := fun t => w t * (g t - a.P t * f t / (w t * a.Y t))^2)
    · intro t ht
      have h := sub (interior_subset ht)
      rw [interior_Icc] at ht
      have ne : t ≠ a.z := by rcases hz with l|r <;> linarith [ht.1,ht.2]
      have k := square (pos t) (a.only t h ne) (d t) (a.ode t h) (a.flux t h)
      have m := (primitive_deriv hc t).sub k
      unfold H at m
      rw [sub_sub_cancel] at m
      exact m.hasDerivWithinAt
    · exact fun t _ => mul_nonneg (pos t).le (sq_nonneg _)
  have l := mono 0 a.z le_rfl a.inner.2.le (Or.inl le_rfl)
  have r := mono a.z 1 a.inner.1.le le_rfl (Or.inr le_rfl)
  have h : D 0 ≤ D 1 := (l (left_mem_Icc.mpr a.inner.1.le)
    (right_mem_Icc.mpr a.inner.1.le) a.inner.1.le).trans
    (r (left_mem_Icc.mpr a.inner.2.le) (right_mem_Icc.mpr a.inner.2.le) a.inner.2.le)
  simpa only [D,H,boundary,a.left,a.right,zero_mul,sub_zero,intervalIntegral.integral_same] using h
#print axioms Wave.picone

end
end Klein.Sys.Shooting

