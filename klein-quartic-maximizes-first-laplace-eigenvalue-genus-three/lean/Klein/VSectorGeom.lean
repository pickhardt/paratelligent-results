import UPlace

/-! Polar coordinates and compactness for the chamber in the trial chart. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Column (t₀)
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

/-- Use the branch of the polar angle in (0, 2π), away from the positive real ray. -/
theorem sector_polar {r φ : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 0.753)
    (h : φ ∈ Set.Ioc (0:ℝ) (2*Real.pi)) (ne : φ ≠ 2*Real.pi) :
    circleMap 0 r φ ∈ sector ↔
      (φ ≤ t₀ ∧ 2*(r*Real.cos φ) ≤ Real.sqrt (t eta^2-3)*(1+r^2)) := by
  have hre : (circleMap 0 r φ).re = r * Real.cos φ := by
    simp [circleMap,Complex.exp_re,Complex.exp_im]
  have him : (circleMap 0 r φ).im = r * Real.sin φ := by
    simp [circleMap,Complex.exp_re,Complex.exp_im]
  have ht : 0 < t₀ := by unfold t₀; positivity
  have hu : t₀ < Real.pi := by unfold t₀; linarith only [Real.pi_pos]
  rw [sector,Set.mem_setOf_eq,norm_circleMap_zero,abs_of_pos hr.1,hre,him]
  constructor
  · rintro ⟨-,hi,ha,he⟩
    refine ⟨?_,he⟩
    have le : φ ≤ Real.pi := by
      by_contra! lt
      have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt)
        (by linarith only [lt_of_le_of_ne h.2 ne])
      rw [Real.sin_sub_pi] at hs
      linarith only [hi,mul_pos hr.1 hs]
    by_contra! lt
    have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr lt)
      (by linarith only [le,ht])
    rw [Real.sin_sub] at hs
    linarith only [ha,mul_pos hr.1 hs]
  · rintro ⟨le,he⟩
    refine ⟨hr.2.trans_lt (by norm_num),mul_nonneg hr.1.le
      (Real.sin_nonneg_of_nonneg_of_le_pi h.1.le (le.trans hu.le)),?_,he⟩
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr le)
      (by linarith only [hu,h.1])
    rw [Real.sin_sub] at hs
    linarith only [mul_nonneg hr.1.le hs]

/-- The angular wedge gives the lower bound on the real coordinate needed to
choose the inner branch of the circular edge. -/
theorem sector_radius {z : ℂ} (h : z ∈ sector) : ‖z‖ ≤ 0.301 := by
  have hc : 0.9009 ≤ Real.cos t₀ := by linarith only [Column.ct.1]
  have hs : 0 < Real.sin t₀ := by linarith only [Column.st.1]
  have hd : Real.sqrt (t eta^2-3) ≤ 0.4971 := by
    rw [radial_sq]
    linarith only [Column.heightD.2]
  have ha := mul_nonneg (show 0 ≤ Real.cos t₀ by linarith only [hc]) h.2.1
  have re0 := nonneg_of_mul_nonneg_right (ha.trans h.2.2.1) hs
  have hl : Real.cos t₀ * ‖z‖ ≤ z.re := by
    have a := pow_le_pow_left₀ ha h.2.2.1 2
    rw [mul_pow,mul_pow,Real.sin_sq] at a
    have sq : (Real.cos t₀ * ‖z‖)^2 ≤ z.re^2 := by
      rw [mul_pow,Complex.sq_norm,Complex.normSq_apply]
      linarith only [a]
    nlinarith only [sq,re0]
  have lo := (mul_le_mul_of_nonneg_right hc (norm_nonneg z)).trans hl
  have hi := h.2.2.2.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  by_contra! lt
  nlinarith only [lo,hi,lt,mul_pos (sub_pos.mpr lt) (sub_pos.mpr h.1)]

theorem sector_bound {z : ℂ} (h : z ∈ sector) : ‖z‖ ≤ 0.753 :=
  (sector_radius h).trans (by norm_num)

theorem sector_compact : IsCompact sector := by
  have a : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have b : IsClosed {z : ℂ | Real.cos t₀*z.im ≤ Real.sin t₀*z.re} := by
    apply isClosed_le <;> fun_prop
  have c : IsClosed {z : ℂ | 2*z.re ≤ Real.sqrt (t eta^2-3)*(1+‖z‖^2)} := by
    apply isClosed_le <;> fun_prop
  convert (isCompact_closedBall (0:ℂ) 0.753).inter_right (a.inter (b.inter c)) using 1
  ext z
  simp only [Set.mem_inter_iff,mem_closedBall,dist_zero_right,Set.mem_setOf_eq]
  exact ⟨fun h => ⟨sector_bound h,h.2⟩,fun h => ⟨h.1.trans_lt (by norm_num),h.2⟩⟩

#print axioms sector_polar
#print axioms sector_radius
#print axioms sector_bound
#print axioms sector_compact
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
