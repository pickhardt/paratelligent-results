import RadialGlue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Pointwise quasimode estimates without a residual symmetry assumption

Keep the denominator of the partition of unity until estimating the
commutator. The inequality (1 + 2t)/(1+t)^2 ≤ 1 saves a factor two.
The estimates now suffice even after applying Cauchy–Schwarz to all
component errors separately. -/
namespace Bolza.Quasi
open Radial
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def cost (D G : ℝ) : ℝ := 0.0000000001 + 2888 * |D| + 64 * |G|

/-- Data of one neighboring tile in the frame of the central tile.
The two differences are relative to the central field. -/
structure Side (D G : ℝ) where
  z : ℂ
  near : ‖z‖^2 ≤ 0.23
  diff : ℝ
  grad : ℂ
  V : ℂ
  lap : ℝ
  value : |diff| ≤ |D|
  slope : ‖grad‖ ≤ |G|
  cutoff : ‖V‖ ≤ rawG z
  second : |lap| ≤ rawL z

variable {D G : ℝ}

def Side.term (a : Side D G) (u : ℝ) (v : ℂ) : ℝ :=
  a.lap * (a.diff-u) - 2 * ⟪a.V, a.grad-v⟫_ℝ

/-- The displacement, gradient displacement, and residual of the
glued component. The identities are the product rules for the product
of the weight sum with the glued field, with positive Laplacian. -/
structure Patch (t : Family) (D G u e : ℝ) where
  p : ℂ
  center : ‖p‖^2 ≤ 0.17
  a : Side D G
  b : Side D G
  v : ℂ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  local₁ : |r₁| ≤ t.error p
  local₂ : |r₂| ≤ t.error a.z
  local₃ : |r₃| ≤ t.error b.z
  glued : (1 + (weight a.z + weight b.z))*u =
    weight a.z * a.diff + weight b.z * b.diff
  gradient : (1 + (weight a.z + weight b.z)) • v =
    (weight a.z • a.grad + weight b.z • b.grad) +
    ((a.diff-u) • a.V + (b.diff-u) • b.V)
  product : (1 + (weight a.z + weight b.z))*e =
    (r₁ + weight a.z*r₂ + weight b.z*r₃) + (a.term u v + b.term u v)

namespace Patch
variable {t : Family} {u e : ℝ} (h : Patch t D G u e)

def chart : Chart := ⟨h.p,h.a.z,h.b.z,h.center,h.a.near,h.b.near⟩

private theorem sharpen (c : Chart) : 0 ≤ c.inv ∧ c.inv ≤ 1 ∧
    0 ≤ c.factor ∧ c.factor*c.inv ≤ 1 := by
  have ht : 0 ≤ c.total := add_nonneg (raw _ c.hq).1 (raw _ c.hr).1
  have hi : 0 ≤ c.inv := by unfold Chart.inv; positivity
  refine ⟨hi,inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1+c.total),
    by unfold Chart.factor; positivity,?_⟩
  unfold Chart.factor Chart.inv
  field_simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg c.total]

theorem value (h : Patch t D G u e) : |u| ≤ h.chart.total*h.chart.inv*|D| := by
  have p := (raw _ h.a.near).1
  have q := (raw _ h.b.near).1
  have pos : 0 < 1 + h.chart.total := by
    change 0 < 1 + (weight h.a.z + weight h.b.z)
    positivity
  rw [show h.chart.total*h.chart.inv*|D| = (h.chart.total*|D|)/(1+h.chart.total) by
        unfold Chart.inv; rw [div_eq_mul_inv]; ring, le_div_iff₀ pos, mul_comm,
      ← abs_of_pos pos, ← abs_mul]
  change |(1+(weight h.a.z + weight h.b.z))*u| ≤ (weight h.a.z + weight h.b.z) * |D|
  rw [h.glued,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg p]; exact mul_le_mul_of_nonneg_left h.a.value p
  · rw [abs_mul,abs_of_nonneg q]; exact mul_le_mul_of_nonneg_left h.b.value q

include h in
theorem error : |u| ≤ |D| := by
  have t0 : 0 ≤ h.chart.total := add_nonneg (raw _ h.a.near).1 (raw _ h.b.near).1
  have g : h.chart.total * h.chart.inv ≤ 1 := by
    unfold Chart.inv
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]; linarith
  exact h.value.trans (mul_le_of_le_one_left (abs_nonneg D) g)

private theorem side (a : Side D G) : |a.diff-u| ≤ h.chart.factor*|D| := by
  unfold Chart.factor
  rw [add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add a.value h.value)

private theorem grad_bound :
    ‖h.v‖ ≤ h.chart.total*h.chart.inv*|G| + 32*h.chart.inv*(h.chart.factor*|D|) := by
  obtain ⟨p,d,_⟩ := raw _ h.a.near
  obtain ⟨q,f,_⟩ := raw _ h.b.near
  have pos : 0 < 1 + h.chart.total := by
    change 0 < 1 + (weight h.a.z + weight h.b.z)
    positivity
  have g := (sharpen h.chart).2.2.1
  have l : (1+h.chart.total)*‖h.v‖ ≤
      h.chart.total*|G| + 32*(h.chart.factor*|D|) := by
    rw [← Real.norm_of_nonneg pos.le, ← norm_smul]
    change ‖(1+(weight h.a.z + weight h.b.z)) • h.v‖ ≤ _
    rw [h.gradient]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      ((norm_add_le _ _).trans ?_))
    · rw [norm_smul,norm_smul,Real.norm_of_nonneg p,Real.norm_of_nonneg q]
      change _ ≤ (weight h.a.z + weight h.b.z)*|G|
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h.a.slope p)
        (mul_le_mul_of_nonneg_left h.b.slope q)
    · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      have a := mul_le_mul (h.side h.a) (h.a.cutoff.trans d) (norm_nonneg _) (by positivity)
      have b := mul_le_mul (h.side h.b) (h.b.cutoff.trans f) (norm_nonneg _) (by positivity)
      linarith only [a,b]
  have j := mul_le_mul_of_nonneg_right l (sharpen h.chart).1
  rw [mul_comm (1+h.chart.total),mul_assoc,show (1+h.chart.total)*h.chart.inv = 1 from
    mul_inv_cancel₀ pos.ne',mul_one] at j
  linarith only [j]

private theorem term_bound (a : Side D G) :
    |a.term u h.v| ≤ 420*(h.chart.factor*|D|) +
      32*(h.chart.factor*|G| + 32*h.chart.inv*(h.chart.factor*|D|)) := by
  obtain ⟨_,g,l⟩ := raw _ a.near
  have f := (sharpen h.chart).2.2.1
  have d := (sharpen h.chart).1
  have j := mul_le_mul (a.second.trans l) (h.side a) (abs_nonneg _) (by norm_num)
  have e : ‖a.grad-h.v‖ ≤ h.chart.factor*|G| + 32*h.chart.inv*(h.chart.factor*|D|) := by
    apply (norm_sub_le _ _).trans
    have k := h.grad_bound
    unfold Chart.factor at *
    linarith only [k,a.slope]
  have k := (abs_real_inner_le_norm a.V (a.grad-h.v)).trans
    (mul_le_mul (a.cutoff.trans g) e (norm_nonneg _) (by norm_num))
  unfold Side.term
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [j,k]

include h in
theorem residual : |e| ≤ cost D G := by
  obtain ⟨p,_,_⟩ := raw _ h.a.near
  obtain ⟨q,_,_⟩ := raw _ h.b.near
  have pos : 0 < 1 + h.chart.total := by
    change 0 < 1 + (weight h.a.z + weight h.b.z)
    positivity
  have i : |h.r₁ + weight h.a.z*h.r₂ + weight h.b.z*h.r₃| ≤
      (1+h.chart.total)*0.0000000001 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg q]
    have l := (abs_add_le h.r₁ (weight h.a.z*h.r₂))
    rw [abs_mul,abs_of_nonneg p] at l
    change _ ≤ (1+(weight h.a.z+weight h.b.z))*0.0000000001
    linarith only [l,h.local₁.trans (t.tile_bound _ (by linarith [h.center])),
      mul_le_mul_of_nonneg_left (h.local₂.trans (t.tile_bound _ h.a.near)) p,
      mul_le_mul_of_nonneg_left (h.local₃.trans (t.tile_bound _ h.b.near)) q]
  have m : (1+h.chart.total)*|e| ≤
      (1+h.chart.total)*0.0000000001 +
      2*(420*(h.chart.factor*|D|) +
        32*(h.chart.factor*|G| + 32*h.chart.inv*(h.chart.factor*|D|))) := by
    rw [← abs_of_pos pos,← abs_mul]
    change |(1+(weight h.a.z+weight h.b.z))*e| ≤ _
    rw [h.product,two_mul,abs_of_pos pos]
    exact (abs_add_le _ _).trans (add_le_add i ((abs_add_le _ _).trans
      (add_le_add (h.term_bound h.a) (h.term_bound h.b))))
  obtain ⟨nn,j,_,k⟩ := sharpen h.chart
  have l := mul_le_mul_of_nonneg_right m nn
  rw [mul_comm (1+h.chart.total) |e|,mul_assoc,
    show (1+h.chart.total)*h.chart.inv = 1 from mul_inv_cancel₀ pos.ne',mul_one] at l
  have v := mul_le_mul_of_nonneg_right k (abs_nonneg D)
  have w := mul_le_mul_of_nonneg_right k (abs_nonneg G)
  have z := mul_le_mul_of_nonneg_right v nn
  have t₀ := mul_le_mul_of_nonneg_right j (abs_nonneg D)
  have g : (1+h.chart.total)*h.chart.inv*0.0000000001 = 0.0000000001 := by
    rw [show (1+h.chart.total)*h.chart.inv = 1 from mul_inv_cancel₀ pos.ne',one_mul]
  unfold cost
  linarith only [l,v,w,z,t₀,g]

#print axioms error
#print axioms residual
end Patch
end
end Bolza.Quasi
