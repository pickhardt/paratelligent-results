import RealInfinityRoot

/-! In the reciprocal coordinates u=1/x, v=y/x³, the Bolza equation
becomes v²=u−u⁵.  A global inverse on the entire part over |u|<1 is
given by t=v(1−u⁴)⁻¹ᐟ². This identifies the Laurent parameter at
infinity without a covering multiplicity. -/
namespace Bolza.Geo.InfinityChart
open PC PeriodNorm
noncomputable section
set_option maxHeartbeats 1200000

def point (t : ℂ) : ℂ × ℂ := (t^2,t / Infinity.kernel t)

def coordinate (q : ℂ × ℂ) : ℂ := q.2 * root (q.1^4)

theorem point_zero : point 0 = (0,0) := by simp [point]

theorem analytic_point {t : ℂ} (ht : ‖t‖ < 1) : AnalyticAt ℂ point t :=
  (analyticAt_id.fun_pow 2).prod
    (analyticAt_id.fun_div (analytic_kernel ht) (kernel_ne ht))

theorem deriv_v : deriv (fun t => (point t).2) 0 = 1 := by
  have d := (analytic_kernel (t := 0) (by simp)).differentiableAt.hasDerivAt
  have q := (hasDerivAt_id' (0:ℂ)).div d (by rw [kernel_zero]; exact one_ne_zero)
  exact q.deriv.trans (by simp [kernel_zero])

theorem equation {t : ℂ} (ht : ‖t‖ < 1) :
    (point t).2 ^ 2 = (point t).1 - (point t).1 ^ 5 := by
  change (t / Infinity.kernel t)^2 = t^2 - (t^2)^5
  rw [div_pow,Infinity.kernel_sq ht,div_inv_eq_mul]
  ring

theorem point_small {t : ℂ} (ht : ‖t‖ < 1) : ‖(point t).1‖ < 1 := by
  change ‖t^2‖ < 1
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) ht (by decide)

theorem reciprocal {t : ℂ} (ht : ‖t‖ < 1) (hn : t ≠ 0) :
    point t = ((Infinity.x t)⁻¹, Infinity.y t / Infinity.x t ^ 3) := by
  have hk := kernel_ne ht
  simp only [point,Infinity.x,Infinity.y,zpow_neg,zpow_ofNat,inv_inv,Prod.mk.injEq,true_and]
  field_simp
  ring

private theorem fourth {u : ℂ} (hu : ‖u‖ < 1) : ‖u^4‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hu (by decide)

theorem analytic_coordinate {q : ℂ × ℂ} (hq : ‖q.1‖ < 1) :
    AnalyticAt ℂ coordinate q :=
  analyticAt_snd.fun_mul ((analytic_root (fourth hq)).comp
    (f := fun p : ℂ × ℂ => p.1^4) (analyticAt_fst.fun_pow 4))

theorem coordinate_sq {q : ℂ × ℂ} (hq : ‖q.1‖ < 1)
    (e : q.2^2 = q.1 - q.1^5) : coordinate q ^ 2 = q.1 := by
  have r : root (q.1^4) ^ 2 = (1-q.1^4)⁻¹ := root_square (fourth hq)
  have h : 1-q.1^4 ≠ 0 := sub_ne_zero.mpr (by
    intro a
    have b := fourth hq
    rw [← a,norm_one] at b
    exact b.false)
  rw [coordinate,mul_pow,e,r,show q.1 - q.1^5 = q.1*(1-q.1^4) by ring,
    mul_assoc,mul_inv_cancel₀ h,mul_one]

theorem coordinate_small {q : ℂ × ℂ} (hq : ‖q.1‖ < 1)
    (e : q.2^2 = q.1 - q.1^5) : ‖coordinate q‖ < 1 := by
  rw [← coordinate_sq hq e, norm_pow] at hq
  exact lt_of_not_ge fun h => (not_le_of_gt hq) (one_le_pow₀ h)

theorem left_inverse {t : ℂ} (ht : ‖t‖ < 1) : coordinate (point t) = t := by
  change t / Infinity.kernel t * root ((t^2)^4) = t
  rw [← pow_mul]
  exact div_mul_cancel₀ t (kernel_ne ht)

theorem right_inverse {q : ℂ × ℂ} (hq : ‖q.1‖ < 1)
    (e : q.2^2 = q.1 - q.1^5) : point (coordinate q) = q := by
  have r : Infinity.kernel (coordinate q) = root (q.1^4) := by
    change root (coordinate q ^ (2*4)) = _
    rw [pow_mul,coordinate_sq hq e]
  refine Prod.ext (coordinate_sq hq e) ?_
  change coordinate q / Infinity.kernel (coordinate q) = q.2
  rw [r,coordinate,mul_div_cancel_right₀ _ (root_ne (fourth hq))]

/-- An analytic coordinate around infinity, compatible on the punctured
disk with the affine coordinates used to compute the differential. -/
structure IsChart (P : ℂ → ℂ × ℂ) (Q : ℂ × ℂ → ℂ) : Prop where
  point_zero : P 0 = (0,0)
  analytic_point : ∀ t : ℂ, ‖t‖ < 1 → AnalyticAt ℂ P t
  deriv_v : deriv (fun t => (P t).2) 0 = 1
  point_small : ∀ t : ℂ, ‖t‖ < 1 → ‖(P t).1‖ < 1
  equation : ∀ t : ℂ, ‖t‖ < 1 → (P t).2 ^ 2 = (P t).1 - (P t).1 ^ 5
  reciprocal : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
    P t = ((Infinity.x t)⁻¹, Infinity.y t / Infinity.x t ^ 3)
  analytic_coordinate : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → AnalyticAt ℂ Q q
  coordinate_small : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → q.2^2 = q.1 - q.1^5 → ‖Q q‖ < 1
  left_inverse : ∀ t : ℂ, ‖t‖ < 1 → Q (P t) = t
  right_inverse : ∀ q : ℂ × ℂ, ‖q.1‖ < 1 → q.2^2 = q.1 - q.1^5 → P (Q q) = q

theorem chart : IsChart point coordinate where
  point_zero := point_zero
  analytic_point := fun _ => analytic_point
  deriv_v := deriv_v
  point_small := fun _ => point_small
  equation := fun _ => equation
  reciprocal := fun _ => reciprocal
  analytic_coordinate := fun _ => analytic_coordinate
  coordinate_small := fun _ => coordinate_small
  left_inverse := fun _ => left_inverse
  right_inverse := fun _ => right_inverse

#print axioms deriv_v
#print axioms right_inverse
#print axioms chart
end
end Bolza.Geo.InfinityChart
