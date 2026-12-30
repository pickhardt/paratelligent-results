import KDensitySamples
import KDensityMath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The argument permits any angular coordinate and every radius at most
0.301. The integration functional is independent of the coefficient checks.
Its geometric realization and the Fourier identities of the column are
recorded where the tile integrals enter the spectral comparison. -/
namespace Klein.KDensity
open Real Finset
noncomputable section
set_option maxHeartbeats 1800000

def raw (e : ℤ) (d p : ℕ) : ℝ :=
  ∑ i ∈ range (count d), momentR d i false * coeffPair e d p i

def phase (d : ℕ) (z : Point) := (7*d:ℕ) * z.θ

def part (e : ℤ) (d p : ℕ) (z : Point) : ℝ :=
  (raw e d p * cos (phase d z) - im e d p * sin (phase d z)) * z.r^degree e d p

/-- Squared column norm for e = 0, or one of the two squared polar
derivative norms for e = ±1. The latter are added and divided by eight. -/
def field (e : ℤ) (z : Point) : ℝ :=
  ∑ d ∈ range 20, (copies d : ℝ) * (∑ p ∈ range 171, part e d p z)

def value := field 0
def energy (z : Point) := (field 1 z + field (-1) z) / 8

theorem directional (x y t : ℝ) : |x*cos t - y*sin t| ≤ Real.sqrt (x*x+y*y) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have h := congrArg (fun a : ℝ => (x*x+y*y)*a) (Real.sin_sq_add_cos_sq t)
  dsimp only at h
  linarith only [h,sq_nonneg (x*sin t + y*cos t)]

def centeredPart (e : ℤ) (d p : ℕ) (z : Point) : ℝ :=
  (re e d p * cos (phase d z) - im e d p * sin (phase d z)) * z.r^degree e d p

theorem centered_bound (e : ℤ) (d p : ℕ) (z : Point) :
    |centeredPart e d p z| ≤ coeffNorm e d p * (301/1000)^degree e d p := by
  unfold centeredPart
  rw [abs_mul,abs_of_nonneg (pow_nonneg z.nonneg _)]
  exact mul_le_mul (directional _ _ _) (pow_le_pow_left₀ z.nonneg z.radius _)
    (pow_nonneg z.nonneg _) (Real.sqrt_nonneg _)

theorem centered_identity (e : ℤ) (d p : ℕ) (z : Point) :
    part e d p z = centeredPart e d p z + (offset e d p : ℝ) := by
  by_cases h : e=0 ∧ d=0 ∧ p=0
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp [part,centeredPart,phase,degree,re,raw,offset]
  · simp [part,centeredPart,re,raw,offset,h]

def baseline (e : ℤ) : ℝ := if e=0 then 56 else 0

theorem field_identity (e : ℤ) (z : Point) :
    field e z - baseline e =
      ∑ d ∈ range 20, (copies d : ℝ) * (∑ p ∈ range 171, centeredPart e d p z) := by
  have h : (∑ d ∈ range 20, (copies d : ℝ) *
      (∑ p ∈ range 171, (offset e d p:ℝ))) = baseline e := by
    by_cases he : e = 0
    · subst e
      rw [Finset.sum_eq_single 0]
      · norm_num [copies,offset,baseline]
      · intro d _ hd
        simp [offset,hd]
      · simp
    · simp [offset,he,baseline]
  unfold field
  simp only [centered_identity,Finset.sum_add_distrib,mul_add,h,add_sub_cancel_right]

theorem field_bound (e : ℤ) (z : Point) :
    |field e z - baseline e| ≤ envelope e := by
  rw [field_identity]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  have pos : 0 ≤ (copies d : ℝ) := by unfold copies; split <;> norm_num
  rw [abs_mul,abs_of_nonneg pos]
  apply mul_le_mul_of_nonneg_left _ pos
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => centered_bound e d p z)

#print axioms field_bound
end
end Klein.KDensity
