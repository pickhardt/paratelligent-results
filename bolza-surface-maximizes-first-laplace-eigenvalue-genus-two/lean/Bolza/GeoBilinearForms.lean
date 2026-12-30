import PeriodGraphSource

/-! Differential forms on the punctured affine chart of the Bolza curve.
We use ordinary integer-indexed Laurent coefficients at infinity.  The
progressions used in the explicit calculation give such coefficients by
extension by zero, preserving the full convergent expansion. -/
namespace Bolza.PC.Bilinear
open Filter Topology
noncomputable section
set_option maxHeartbeats 800000

/-- The function multiplying dx away from the ramification locus. -/
abbrev Diff := ℂ → ℂ → ℂ

def monic (i : ℕ) : Diff := fun x y => x^i / y

/-- The pullback in any finite analytic parametrization extends analytically
through every ramification point. -/
def Regular (f : Diff) : Prop :=
  ∀ (x y : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ x t → AnalyticAt ℂ y t →
    (∀ᶠ s in 𝓝 t, y s ^ 2 = x s ^ 5 - x s) →
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g t ∧
      ∀ᶠ s in 𝓝 t, y s ≠ 0 → g s = deriv x s * f (x s) (y s)

/-- The coefficient of t⁻¹ is zero, so the local primitive has no logarithm. -/
structure Expansion (f : Diff) where
  coeff : ℤ → ℂ
  bounded : ∃ m : ℤ, ∀ k < m, coeff k = 0
  residue : coeff (-1) = 0
  series : ∀ t : ℂ, ‖t‖ < 1 → t ≠ 0 →
    HasSum (fun k : ℤ => coeff k * t^k)
      (deriv Infinity.x t * f (Infinity.x t) (Infinity.y t))

def Holomorphic (f : Diff) : Prop :=
  Regular f ∧ ∃ a : Expansion f, ∀ k < 0, a.coeff k = 0

theorem monic_regular (i : ℕ) (h : FiniteRegular i) : Regular (monic i) := by
  intro x y t hx hy e
  obtain ⟨g,hg,r⟩ := h x y t hx hy e
  refine ⟨g,hg,?_⟩
  filter_upwards [r] with s hs
  intro hn
  rw [hs hn,monic,← mul_div_assoc,mul_comm]

variable {i : ℕ} (a : Laurent i)

theorem inj : Function.Injective a.exponent := by
  intro m n e
  unfold Laurent.exponent at e
  have h : (a.step : ℤ) ≠ 0 := by exact_mod_cast a.pos.ne'
  exact_mod_cast mul_left_cancel₀ h (add_left_cancel e)

def extended : ℤ → ℂ := Function.extend a.exponent a.coeff (fun _ => 0)

theorem included (n : ℕ) : extended a (a.exponent n) = a.coeff n :=
  (inj a).extend_apply _ _ _

theorem outside (k : ℤ) (hk : k ∉ Set.range a.exponent) : extended a k = 0 :=
  Function.extend_apply' _ _ _ hk

theorem lower (k : ℤ) (hk : k < a.start) : extended a k = 0 := by
  apply outside
  rintro ⟨n,rfl⟩
  unfold Laurent.exponent at hk
  exact (not_le_of_gt hk) (le_add_of_nonneg_right (by positivity))

def expand : Expansion (monic i) where
  coeff := extended a
  bounded := ⟨a.start,lower a⟩
  residue := outside a _ (by rintro ⟨n,hn⟩; exact a.clean n hn)
  series t ht hn := by
    apply ((inj a).hasSum_iff (f := fun k => extended a k * t^k)
      (by intro k hk; simp only [outside a k hk,zero_mul])).mp
    simp only [Function.comp_def,included,monic,← mul_div_assoc]
    rw [mul_comm (deriv Infinity.x t)]
    exact a.sum t ht hn

theorem monic_holomorphic (j : ℕ) (hj : j < 2) : Holomorphic (monic j) := by
  refine ⟨monic_regular j (finite_regular j), expand (Laurent.expansion j),?_⟩
  intro k hk
  apply lower
  change k < 2 - 2 * (j:ℤ)
  omega

#print axioms expand
#print axioms monic_holomorphic
end
end Bolza.PC.Bilinear
