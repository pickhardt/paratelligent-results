import MirrorMathLens
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Coordinate bounds for the value and the derivative vectors used by a
gluing patch. The component axes may be rotated independently of the
coordinate chart. Only their norms enter the triangle inequality. -/
namespace Bolza.Mirror
open Finset
noncomputable section
set_option maxHeartbeats 2300000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {start len a b : ℕ} {w : ℂ}

def vector (start len : ℕ) (e : ℕ → V) (w : ℂ) : V :=
  ∑ q ∈ range len, (error (start+q) w).re • e q

/-- The mirror-coordinate velocity of a tangent vector measured in an
orthonormal frame for the Poincaré metric. -/
def velocity (w v : ℂ) : ℂ := (((1 - ‖w‖^2)/2:ℝ):ℂ) * v

def vectorD (start len : ℕ) (e : ℕ → V) (w v : ℂ) : V :=
  deriv (fun s : ℝ => vector start len e (w+(s:ℂ)*velocity w v)) 0

private theorem vector_le (e : ℕ → V) (he : ∀ q < len, ‖e q‖ ≤ 1) (x : ℕ → ℂ) :
    ‖∑ q ∈ range len, (x q).re • e q‖ ≤ ∑ q ∈ range len, ‖x q‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro q hq
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (he q (mem_range.mp hq))).trans
    (Complex.abs_re_le_norm _)

private theorem unit_direction (H : ErrorBounds start len a b w) (e : ℕ → V)
    (he : ∀ q < len, ‖e q‖ ≤ 1) (u : ℂ) (hu : ‖u‖ ≤ 1) :
    ∃ d : V, HasDerivAt (fun s : ℝ => vector start len e (w+(s:ℂ)*u)) d 0 ∧
      ‖d‖ ≤ (b:ℝ)/10^12 := by
  let f := fun (q : ℕ) (s : ℝ) => error (start+q) (w+(s:ℂ)*u)
  let z := fun q => deriv (f q) 0
  obtain ⟨g,h⟩ := H.2 (fun _ => u) (fun _ _ => hu)
  refine ⟨∑ q ∈ range len, (z q).re • e q, ?_, (vector_le e he z).trans h⟩
  refine HasDerivAt.sum (A := fun q s => (f q s).re • e q) ?_
  intro q hq
  have p : HasDerivAt (f q) (z q) 0 := (g q (mem_range.mp hq)).hasDerivAt
  have r : HasDerivAt (fun s => (f q s).re) (z q).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 p
  exact r.smul_const _

theorem velocity_norm (hw : ‖w‖ < 1) (v : ℂ) :
    ‖velocity w v‖ = (1-‖w‖^2)/2 * ‖v‖ := by
  have h : 0 ≤ (1-‖w‖^2)/2 := by nlinarith [norm_nonneg w]
  rw [velocity, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

/-- The value and derivative hypotheses of a patch, for one neighboring
tile. Apply once to each transition, with its own channel axes. -/
theorem ErrorBounds.vector_bounds (H : ErrorBounds start len a b w)
    (hw : ‖w‖ < 1) (e : ℕ → V) (he : ∀ q < len, ‖e q‖ ≤ 1) :
    ‖vector start len e w‖ ≤ |(a:ℝ)/10^12| ∧
    ∀ v, ‖vectorD start len e w v‖ ≤ ‖v‖ * |(b:ℝ)/10^12| := by
  constructor
  · exact (vector_le e he (fun q => error (start+q) w)).trans (H.1.trans (le_abs_self _))
  intro v
  let u := velocity w v / (‖v‖:ℂ)
  have hu : ‖u‖ ≤ 1 := by
    unfold u
    rw [norm_div, velocity_norm hw, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v)]
    exact div_le_one_of_le₀ (mul_le_of_le_one_left (norm_nonneg v)
      (by linarith [sq_nonneg ‖w‖])) (norm_nonneg v)
  have e₁ : (‖v‖:ℂ) * u = velocity w v := by
    by_cases hv : v = 0
    · simp [hv, velocity, u]
    have hn : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hv)
    exact mul_div_cancel₀ _ hn
  obtain ⟨d,h,hb⟩ := unit_direction H e he u hu
  have sc : HasDerivAt (fun s : ℝ => s*‖v‖) ‖v‖ 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const ‖v‖
  have r := h.scomp_of_eq (0:ℝ) sc (by simp)
  have eq : (fun s : ℝ => vector start len e (w+(s:ℂ)*velocity w v)) =
      (fun s : ℝ => vector start len e (w+(s:ℂ)*u)) ∘ (fun s : ℝ => s*‖v‖) := by
    funext s
    simp only [Function.comp_apply, Complex.ofReal_mul, mul_assoc, e₁]
  rw [vectorD, eq, r.deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
  exact mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (norm_nonneg _)

#print axioms ErrorBounds.vector_bounds

/-- One neighboring coordinate chart together with its component axes
and the rotation or reflection relating the two unit tangent frames. -/
structure Transition (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  point : ℂ
  interior : ‖point‖ < 1
  here : ‖mobius point‖^2 ≤ 0.23
  there : ‖mobius (-star point)‖^2 ≤ 0.23
  axes : ℕ → V
  short : ∀ q, ‖axes q‖ ≤ 1
  turn : ℂ →ₗᵢ[ℝ] ℂ

def valueUnits : Radial.Family → ℕ
  | .T => 4
  | .U | .E => 10

def slopeUnits : Radial.Family → ℕ
  | .T => 210
  | .U | .E => 600

namespace Transition

variable (x : Transition V) (t : Radial.Family)

def d : V := vector (offset t) t.entries.length x.axes x.point

def g (v : ℂ) : V := vectorD (offset t) t.entries.length x.axes x.point (x.turn v)

theorem costs :
    ‖x.d t‖ ≤ |(valueUnits t : ℝ)/10^12| ∧
    ∀ v, ‖x.g t v‖ ≤ ‖v‖ * |(slopeUnits t : ℝ)/10^12| := by
  have h := chart_bounds x.point x.interior x.here x.there
  have b : ErrorBounds (offset t) t.entries.length (valueUnits t) (slopeUnits t) x.point := by
    cases t with
    | T => exact h.1
    | U => exact h.2.1
    | E => exact h.2.2
  obtain ⟨d₀,d₁⟩ := b.vector_bounds x.interior x.axes (fun q _ => x.short q)
  exact ⟨d₀, fun v => by simpa only [g, LinearIsometry.norm_map] using d₁ (x.turn v)⟩

end Transition

/-- These are precisely the four discrepancy estimates for dq, dr, gq,
and gr in the product rule for the two neighboring tiles. -/
theorem patch_bounds (t : Radial.Family) (q r : Transition V) :
    ‖q.d t‖ ≤ |(valueUnits t : ℝ)/10^12| ∧
    ‖r.d t‖ ≤ |(valueUnits t : ℝ)/10^12| ∧
    (∀ v, ‖q.g t v‖ ≤ ‖v‖ * |(slopeUnits t : ℝ)/10^12|) ∧
    (∀ v, ‖r.g t v‖ ≤ ‖v‖ * |(slopeUnits t : ℝ)/10^12|) :=
  ⟨(q.costs t).1, (r.costs t).1, (q.costs t).2, (r.costs t).2⟩

#print axioms patch_bounds

end
end Bolza.Mirror
