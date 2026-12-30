import NineteenLocalCompose

/-! # The two seams of the compactly supported cutoff

The quintic and its first derivative have horizontal tangents at both
endpoints. Taking the one-sided derivatives separately gives global
derivative formulas through order two, including the two circles where
the cutoff becomes constant. -/
namespace Bolza.Quasi.Lens
open Radial Set Topology
noncomputable section
set_option maxHeartbeats 2500000

private theorem fromSides {F D : ℝ → ℝ} (a : ℝ)
    (left : ∀ x ≤ a, HasDerivWithinAt F (D x) (Iic a) x)
    (right : ∀ x ≥ a, HasDerivWithinAt F (D x) (Ici a) x)
    (x : ℝ) : HasDerivAt F (D x) x := by
  rcases lt_trichotomy x a with h|rfl|h
  · exact (left x h.le).hasDerivAt (Iic_mem_nhds h)
  · have joint := (left x le_rfl).union (right x le_rfl)
    rwa [Iic_union_Ici,hasDerivWithinAt_univ] at joint
  · exact (right x h.le).hasDerivAt (Ici_mem_nhds h)

private theorem lower_deriv {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x)
    (h : D 0 = 0) (x : ℝ) :
    HasDerivAt (fun t => F (max 0 t)) (D (max 0 x)) x := by
  refine fromSides (D:=fun t => D (max 0 t)) 0 ?_ ?_ x
  · intro y hy
    dsimp only
    rw [max_eq_left hy,h]
    exact (hasDerivAt_const y (F 0)).hasDerivWithinAt.congr_of_mem
      (fun z hz => congrArg F (max_eq_left hz)) hy
  · intro y hy
    dsimp only
    rw [max_eq_right hy]
    exact (df y).hasDerivWithinAt.congr_of_mem
      (fun z hz => congrArg F (max_eq_right hz)) hy

private theorem upper_deriv {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x)
    (h : D 1 = 0) (x : ℝ) :
    HasDerivAt (fun t => F (min 1 t)) (D (min 1 x)) x := by
  refine fromSides (D:=fun t => D (min 1 t)) 1 ?_ ?_ x
  · intro y hy
    dsimp only
    rw [min_eq_right hy]
    exact (df y).hasDerivWithinAt.congr_of_mem
      (fun z hz => congrArg F (min_eq_right hz)) hy
  · intro y hy
    dsimp only
    rw [min_eq_left hy,h]
    exact (hasDerivAt_const y (F 1)).hasDerivWithinAt.congr_of_mem
      (fun z hz => congrArg F (min_eq_left hz)) hy

private theorem clip_deriv {F D : ℝ → ℝ} (df : ∀ x, HasDerivAt F (D x) x)
    (lo : D 0 = 0) (hi : D 1 = 0) (x : ℝ) :
    HasDerivAt (fun t => F (max 0 (min 1 t))) (D (max 0 (min 1 x))) x :=
  upper_deriv (D:=fun t => D (max 0 t)) (lower_deriv df lo) (by simpa using hi) x

def capped (t : ℝ) := quintic (max 0 (min 1 ((t-0.17)/0.06)))
def capped₁ (t : ℝ) := d1 (max 0 (min 1 ((t-0.17)/0.06))) / 0.06
def capped₂ (t : ℝ) := d2 (max 0 (min 1 ((t-0.17)/0.06))) / 0.06^2

theorem capped_deriv (t : ℝ) : HasDerivAt capped (capped₁ t) t := by
  unfold capped capped₁
  convert (clip_deriv quintic_deriv (by norm_num [d1]) (by norm_num [d1]) _).comp t
    (((hasDerivAt_id' t).sub_const (0.17:ℝ)).div_const 0.06) using 1
  ring

theorem capped₁_deriv (t : ℝ) : HasDerivAt capped₁ (capped₂ t) t := by
  unfold capped₁ capped₂
  convert ((clip_deriv d1_deriv (by norm_num [d2]) (by norm_num [d2]) _).comp t
    (((hasDerivAt_id' t).sub_const (0.17:ℝ)).div_const 0.06)).div_const (0.06:ℝ) using 1
  ring

theorem capped_smooth : ContDiff ℝ 2 capped := by
  have a : deriv capped = capped₁ := funext fun t => (capped_deriv t).deriv
  have b : deriv capped₁ = capped₂ := funext fun t => (capped₁_deriv t).deriv
  refine (contDiff_succ_iff_deriv (n:=1)).mpr
    ⟨fun t => (capped_deriv t).differentiableAt,by simp,?_⟩
  rw [a,contDiff_one_iff_deriv,b]
  refine ⟨fun t => (capped₁_deriv t).differentiableAt,?_⟩
  unfold capped₂ d2
  fun_prop

#print axioms capped_smooth
end
end Bolza.Quasi.Lens
