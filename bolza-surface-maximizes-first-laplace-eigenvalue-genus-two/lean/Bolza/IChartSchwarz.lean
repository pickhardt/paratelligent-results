import IChartUnivalent
import Mathlib.Tactic.Linarith

/-! # Two local Schwarz arguments for the disk metric

At a maximum of the norm of a holomorphic map's differential the
hyperbolic metric gives an explicit derivative inequality in a centered
disk. If the norm were greater than one, the ordinary derivative would
have a strict local maximum in modulus.

Once the hyperbolic derivative is at most one, a map fixing the origin
cannot increase distance to the origin. On a closed subdisk any positive
maximum of the radial displacement would decrease too slowly along the
inward radius. Equality of the derivative norm at the origin then forces
a rotation by the maximum modulus principle applied to the divided
difference. No global lift of the map to a self-map of the disk is needed.
-/
namespace Bolza.Crossing.DiskMap
open Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000

variable {f : ℂ → ℂ}

theorem control (a : AnalyticAt ℂ f 0) (b : f 0 = 0)
    (k : ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv f z‖ * (1 - ‖z‖^2) ≤ ‖deriv f 0‖ * (1 - ‖f z‖^2)) :
    ‖deriv f 0‖ ≤ 1 := by
  by_contra! h
  have inc : ∀ᶠ z in 𝓝 (0:ℂ), 1 < ‖dslope f 0 z‖ :=
    (continuousAt_dslope_same.mpr a.differentiableAt).norm.eventually (lt_mem_nhds (by simpa only [dslope_same] using h))
  have less : ∀ᶠ z in 𝓝 (0:ℂ), z ≠ 0 → ‖deriv f z‖ < ‖deriv f 0‖ := by
    filter_upwards [k,inc,ball_mem_nhds (0:ℂ) one_pos] with z d e m
    intro n
    have u : ‖z‖ < 1 := by simpa using m
    have gap : 0 < 1 - ‖z‖^2 :=
      sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) u (by decide : 2 ≠ 0))
    have g : ‖z‖ < ‖f z‖ := by
      have r := congrArg norm (sub_smul_dslope f 0 z)
      rw [b,sub_zero,sub_zero,norm_smul] at r
      rw [← r]
      exact lt_mul_of_one_lt_right (norm_pos_iff.mpr n) e
    have v : 1 - ‖f z‖^2 < 1 - ‖z‖^2 :=
      sub_lt_sub_left (pow_lt_pow_left₀ g (norm_nonneg _) (by decide : 2 ≠ 0)) _
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt d (mul_lt_mul_of_pos_left v (zero_lt_one.trans h))) gap.le
  have mx : IsLocalMax (norm ∘ deriv f) 0 := by
    filter_upwards [less] with z q
    by_cases w : z = 0
    · exact le_of_eq (congrArg (norm ∘ deriv f) w)
    · exact (q w).le
  have e := Complex.eventually_eq_of_isLocalMax_norm
    (a.deriv.eventually_analyticAt.mono (fun _ hp => hp.differentiableAt)) mx
  obtain ⟨z,⟨j,i⟩,n⟩ := (((less.and e).filter_mono
    (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 (0:ℂ))).and self_mem_nhdsWithin).exists
  exact (j n).ne (congrArg norm i)

private theorem radial {w : ℂ} (h : DifferentiableAt ℂ f w) (d : ‖deriv f w‖ < 1)
    (n : w ≠ 0) : ∃ z : ℂ, ‖z‖ ≤ ‖w‖ ∧ ‖f w‖ - ‖w‖ < ‖f z‖ - ‖z‖ := by
  have bound : ∀ᶠ z in 𝓝 w, ‖dslope f w z‖ < 1 :=
    (continuousAt_dslope_same.mpr h).norm.eventually (gt_mem_nhds (by simpa only [dslope_same] using d))
  have lim : Tendsto (fun t : ℝ => (t:ℂ)*w) (𝓝 1) (𝓝 w) := by
    simpa using ((Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).mul
      (continuousAt_const (y:=w))).tendsto
  have small := ((lim.eventually bound).and (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ))
  obtain ⟨t,⟨k,t0⟩,t1⟩ := (small.and self_mem_nhdsWithin).exists
  change t < 1 at t1
  let z : ℂ := (t:ℂ)*w
  have r : ‖z‖ = t * ‖w‖ := by rw [show z = (t:ℂ)*w from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t0]
  have e : ‖z-w‖ = ‖w‖ - ‖z‖ := by
    rw [r,show z-w = ((t-1:ℝ):ℂ)*w by unfold z;push_cast;ring,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_neg (sub_neg.mpr t1)]
    ring
  have p : ‖z‖ < ‖w‖ := r.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr n) t1)
  have q : ‖f z - f w‖ < ‖w‖ - ‖z‖ := by
    rw [← sub_smul_dslope f w z,norm_smul,e]
    exact mul_lt_of_lt_one_right (sub_pos.mpr p) k
  have g := norm_sub_norm_le (f w) (f z)
  rw [norm_sub_rev] at g
  exact ⟨z,p.le,by linarith⟩

theorem shrink (a : AnalyticAt ℂ f 0) (b : f 0 = 0)
    (k : ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv f z‖ * (1 - ‖z‖^2) ≤ 1 - ‖f z‖^2) :
    ∀ᶠ z in 𝓝 (0:ℂ), ‖f z‖ ≤ ‖z‖ := by
  obtain ⟨R,t,u⟩ := nhds_basis_closedBall.mem_iff.mp
    (a.eventually_analyticAt.and (k.and (eventually_mem_set.mpr (ball_mem_nhds (0:ℂ) one_pos))))
  let F := fun z => ‖f z‖ - ‖z‖
  have cont : ContinuousOn F (closedBall 0 R) := fun _ h =>
    ((u h).1.continuousAt.norm.sub continuousAt_id.norm).continuousWithinAt
  obtain ⟨w,j,h⟩ := (isCompact_closedBall 0 R).exists_isMaxOn ⟨0,mem_closedBall_self t.le⟩ cont
  filter_upwards [closedBall_mem_nhds (0:ℂ) t] with z m
  by_contra! g
  have pos : 0 < F w := (sub_pos.mpr g).trans_le (h m)
  have n : w ≠ 0 := by intro r; simp [F,r,b] at pos
  obtain ⟨p,d,i⟩ := u j
  have v : ‖w‖ < 1 := by simpa using i
  have gap : 0 < 1 - ‖w‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) v (by decide : 2 ≠ 0))
  have less : ‖deriv f w‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ gap.le
    rw [one_mul]
    exact d.trans_lt (sub_lt_sub_left (pow_lt_pow_left₀
      (sub_pos.mp pos) (norm_nonneg _) (by decide : 2 ≠ 0)) _)
  obtain ⟨y,l,e⟩ := radial p.differentiableAt less n
  exact not_lt_of_ge (h (show y ∈ closedBall 0 R by
    rw [mem_closedBall,dist_zero_right] at j ⊢; exact l.trans j)) e

theorem rotate (a : AnalyticAt ℂ f 0) (b : f 0 = 0) (d : ‖deriv f 0‖ = 1)
    (k : ∀ᶠ z in 𝓝 (0:ℂ), ‖deriv f z‖ * (1 - ‖z‖^2) ≤ 1 - ‖f z‖^2) :
    ∀ᶠ z in 𝓝 (0:ℂ), f z = deriv f 0 * z := by
  have h : AnalyticAt ℂ (dslope f 0) 0 := by
    obtain ⟨p,hp⟩ := a
    exact ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
  have mx : IsLocalMax (norm ∘ dslope f 0) 0 := by
    filter_upwards [shrink a b k] with z e
    by_cases n : z = 0
    · exact le_of_eq (congrArg (norm ∘ dslope f 0) n)
    change ‖dslope f 0 z‖ ≤ ‖dslope f 0 0‖
    rw [dslope_same,d]
    have r := congrArg norm (sub_smul_dslope f 0 z)
    rw [b,sub_zero,sub_zero,norm_smul] at r
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr n)
    rwa [mul_one,r]
  have c := Complex.eventually_eq_of_isLocalMax_norm
    (h.eventually_analyticAt.mono (fun _ hp => hp.differentiableAt)) mx
  filter_upwards [c] with z e
  have q := sub_smul_dslope f 0 z
  rw [e,dslope_same,b,sub_zero,sub_zero,smul_eq_mul,mul_comm] at q
  exact q.symm

#print axioms control
#print axioms rotate
end
end Bolza.Crossing.DiskMap
