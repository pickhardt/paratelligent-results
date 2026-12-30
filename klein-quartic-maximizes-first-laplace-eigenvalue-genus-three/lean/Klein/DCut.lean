import DTiling

/-! A cut at any prescribed budget passes from legs to chains, and
then to the infimum by minimization on the compact quotient. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

namespace Net
variable {X : Type} {N : Net X}

def Cut (N : Net X) (x y : X) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ r →
    ∃ z : N.Space, dist (N.point x) z ≤ t ∧ dist z (N.point y) ≤ r - t

theorem cut_free {x y : X} (e : N.point x = N.point y) : N.Cut x y 0 := by
  intro t ht k
  exact ⟨_,(dist_self _).le.trans ht,(dist_eq_zero.mpr e).le.trans (sub_nonneg.mpr k)⟩

theorem cut_chain (h : ∀ {x y r}, N.leg x y r → N.Cut x y r)
    {x y r} (g : Chain N.leg x y r) : N.Cut x y r := by
  induction g with
  | stay => exact cut_free rfl
  | one q => exact h q
  | @back x y a _ k =>
    intro t ht l
    obtain ⟨z,b,c⟩ := k (a-t) (sub_nonneg.mpr l) (sub_le_self a ht)
    refine ⟨z,?_,(dist_comm _ _).le.trans b⟩
    rw [sub_sub_cancel] at c
    exact (dist_comm _ _).le.trans c
  | @join x y z a b u v k j =>
    intro t ht l
    rcases le_total t a with d|d
    · obtain ⟨w,hw,f⟩ := k t ht d
      have q : dist (N.point y) (N.point z) ≤ b := N.le v
      exact ⟨w,hw,(dist_triangle w (N.point y) _).trans (by linarith only [f,q])⟩
    · obtain ⟨w,hw,f⟩ := j (t-a) (sub_nonneg.mpr d) (by linarith only [l])
      have q : dist (N.point x) (N.point y) ≤ a := N.le u
      exact ⟨w,(dist_triangle _ (N.point y) w).trans
        (by linarith only [hw,q]),by linarith only [f]⟩

theorem cut_space [CompactSpace N.Space] (h : ∀ {x y r}, N.leg x y r → N.Cut x y r)
    (x y : N.Space) (t : ℝ) (ht : 0 ≤ t) (le : t ≤ dist x y) :
    ∃ z, dist x z ≤ t ∧ dist z y ≤ dist x y - t := by
  obtain ⟨x,rfl⟩ := (show ∃ u, N.point u = x from Quotient.inductionOn x fun u => ⟨u,rfl⟩)
  obtain ⟨y,rfl⟩ := (show ∃ u, N.point u = y from Quotient.inductionOn y fun u => ⟨u,rfl⟩)
  obtain ⟨z,hz,f⟩ := (isCompact_closedBall (N.point x) t).exists_isMinOn
    (Metric.nonempty_closedBall.mpr ht) (continuous_id.dist (continuous_const
      (y:=N.point y))).continuousOn
  rw [Metric.mem_closedBall,dist_comm] at hz
  refine ⟨z,hz,le_sub_iff_add_le.mpr ?_⟩
  refine le_csInf (N.connected x y : (N.costs x y).Nonempty) ?_
  intro a g
  obtain ⟨w,k,l⟩ := cut_chain h (show Chain N.leg x y a from g) t ht (le.trans (N.le g))
  have e : dist z (N.point y) ≤ dist w (N.point y) :=
    f (Metric.mem_closedBall.mpr ((dist_comm _ _).le.trans k))
  exact le_sub_iff_add_le.mp (e.trans l)

#print axioms cut_space
end Net
end
end Klein.Hexagonal
