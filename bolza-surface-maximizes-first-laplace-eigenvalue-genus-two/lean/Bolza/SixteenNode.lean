import SixteenNeumann

/-! # Simplicity of the nodal point

Up to any zero the mode is nonnegative, so the flux is nonincreasing
there. A zero flux at that point would force the mode to be constant
all the way back to its positive initial value. Two distinct zeros would
force a zero one-sided derivative at the first of them.
-/
namespace Bolza.Tube.Eigenmode
open Set
variable {ξ : ℝ} (e : Eigenmode ξ)

theorem flux_at_zero {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : e.y x = 0) :
    e.q x < 0 := by
  have sub : Icc 0 x ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hx.2
  have anti : AntitoneOn e.q (Icc 0 x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (e.q_cont.mono sub)
      (f' := fun t => -(R^2*ξ) * (e.y t * weight t)) ?_ ?_
    · exact fun t ht => (e.dq t (sub (interior_subset ht))).hasDerivWithinAt
    intro t ht
    have h := interior_subset ht
    have pos : 0 ≤ e.y t := hy.symm.le.trans (e.decreasing (sub h) hx h.2)
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg R) e.pos.le))
      (mul_nonneg pos (weight_pos t).le)
  by_contra! hn
  have mono : MonotoneOn e.y (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (e.y_cont.mono sub)
      (f' := fun t => e.q t / weight t) ?_ ?_
    · exact fun t ht => (e.dy t (sub (interior_subset ht))).hasDerivWithinAt
    intro t ht
    have h := interior_subset ht
    exact div_nonneg (hn.trans (anti h ⟨hx.1,le_rfl⟩ h.2)) (weight_pos t).le
  exact (not_le.mpr e.start) ((mono ⟨le_rfl,hx.1⟩ ⟨hx.1,le_rfl⟩ hx.1).trans_eq hy)

private theorem no_plateau {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (lt : x < y) (zx : e.y x = 0) (zy : e.y y = 0) : False := by
  have hz (t : ℝ) (ht : t ∈ Icc x y) : e.y t = 0 := by
    have h : t ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩
    exact le_antisymm ((e.decreasing hx h ht.1).trans_eq zx)
      (zy.symm.le.trans (e.decreasing h hy ht.2))
  have d : HasDerivWithinAt e.y 0 (Icc x y) x :=
    (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr hz zx
  have u := uniqueDiffOn_Icc lt x ⟨le_rfl,lt.le⟩
  have z := u.eq_deriv _ (e.dy x hx).hasDerivWithinAt d
  exact (div_neg_of_neg_of_pos (e.flux_at_zero hx zx) (weight_pos x)).ne z

theorem strict_node :
    ∃ c ∈ Ioo (0:ℝ) 1, e.y c = 0 ∧ e.q c ≠ 0 ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ≠ c → e.y x ≠ 0 := by
  obtain ⟨c,hc,h₁,h₂⟩ := e.node
  have z := le_antisymm (h₂ c ⟨le_rfl,hc.2.le⟩) (h₁ c ⟨hc.1.le,le_rfl⟩)
  have h := Ioo_subset_Icc_self hc
  refine ⟨c,hc,z,(e.flux_at_zero h z).ne,?_⟩
  intro x hx ne zx
  rcases lt_or_gt_of_ne ne with l|l
  · exact e.no_plateau hx h l zx z
  · exact e.no_plateau h hx l z zx

#print axioms strict_node
end Bolza.Tube.Eigenmode
