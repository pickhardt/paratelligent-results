import XReturn

/-! # Separation of reflected points
Suppose two points in one deck orbit both lie close to a third point.
Move the third point to the origin to bound the diameter in the
invariant chord ratio. A nontrivial orbit displacement would exceed
this bound by the principal group's trace estimate. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open Hurwitz
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

private theorem recentered_bound (q : Motion) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (e : q.atZ y = 0)
    (h : ‖x-y‖^2 ≤ (1.146:ℝ)^2 * ((1-‖x‖^2)*(1-‖y‖^2))) :
    ‖q.atZ x‖ ≤ 0.754 := by
  have m : ‖q.atZ x - q.atZ y‖^2 ≤
      (1.146:ℝ)^2 * ((1-‖q.atZ x‖^2)*(1-‖q.atZ y‖^2)) := by
    rw [q.chordScale hx hy,q.boundaryScale hx,q.boundaryScale hy]
    refine (mul_le_mul_of_nonneg_left h
      (mul_pos (q.scaleAt_pos hx) (q.scaleAt_pos hy)).le).trans_eq ?_
    ring
  rw [e,sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one] at m
  by_contra! p
  linarith only [m,pow_le_pow_left₀ (by norm_num) p.le 2]

private theorem small_diameter {u v : ℂ} (hu : ‖u‖ ≤ 0.754) (hv : ‖v‖ ≤ 0.754) :
    ‖u-v‖^2 < (12.23:ℝ) * ((1-‖u‖^2)*(1-‖v‖^2)) := by
  have a := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have b := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have t := pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le u v).trans (add_le_add hu hv)) 2
  have h := mul_le_mul (sub_le_sub_left a 1) (sub_le_sub_left b 1)
    (by norm_num) (by linarith only [a])
  linarith only [t,h]

private theorem centered_diameter {x y z : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (a : ‖x-y‖^2 ≤ (1.146:ℝ)^2 * ((1-‖x‖^2)*(1-‖y‖^2)))
    (b : ‖z-y‖^2 ≤ (1.146:ℝ)^2 * ((1-‖z‖^2)*(1-‖y‖^2))) :
    ‖x-z‖^2 < (12.23:ℝ) * ((1-‖x‖^2)*(1-‖z‖^2)) := by
  let q : Motion := ⟨-y,1,by rwa [norm_neg],norm_one⟩
  have e : q.atZ y = 0 := by simp [q,Motion.atZ]
  have t := small_diameter (recentered_bound q hx hy e a) (recentered_bound q hz hy e b)
  rw [q.chordScale hx hz,q.boundaryScale hx,q.boundaryScale hz] at t
  apply lt_of_mul_lt_mul_left _ (mul_pos (q.scaleAt_pos hx) (q.scaleAt_pos hz)).le
  exact t.trans_eq (by ring)

theorem reflected_unique (x y z : ℂ) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1)
    (a : ‖x-y‖^2 ≤ (1.146:ℝ)^2 * ((1-‖x‖^2)*(1-‖y‖^2)))
    (b : ‖z-y‖^2 ≤ (1.146:ℝ)^2 * ((1-‖z‖^2)*(1-‖y‖^2)))
    (e : Related gamma x z) : x = z := by
  have diam := centered_diameter hx hy hz a b
  obtain ⟨f,hf,rfl⟩ := e
  by_contra ne
  have hn : f.origin ≠ 0 ∨ f.phase ≠ 1 := by
    by_contra! h
    exact ne (by simp [Motion.atZ,h.1,h.2])
  have tr := lower eta_spec.1 eta_spec.2 hf hn
  obtain ⟨_,_,be,_,_,_⟩ := Hurwitz.bounds eta_spec.1 eta_spec.2
  have esq : (1.246:ℝ)^2 ≤ eta^2 := pow_le_pow_left₀ (by norm_num) be.1 _
  have lo : 7.29 ≤ 2+3*eta+eta^2 := by linarith only [be.1,esq]
  have le : (12.23:ℝ) ≤ f.halfTraceSq - 1 := by
    linarith only [tr,pow_le_pow_left₀ (by norm_num) lo 2]
  have u : 0 ≤ 1-‖x‖^2 := by nlinarith only [hx,norm_nonneg x]
  have v : 0 ≤ 1-‖f.atZ x‖^2 := by nlinarith only [hz,norm_nonneg (f.atZ x)]
  exact not_le.mpr diam ((mul_le_mul_of_nonneg_right le (mul_nonneg u v)).trans
    (f.trace_displacement hx))

#print axioms reflected_unique
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
