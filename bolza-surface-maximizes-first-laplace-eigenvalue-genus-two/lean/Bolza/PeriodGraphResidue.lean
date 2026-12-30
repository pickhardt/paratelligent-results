import PeriodGraphPlane
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Real.Pi.Bounds

/-! At infinity, x = t⁻² and the monic forms have Laurent exponents
2 - 2h + 8n. The residue of a holomorphic primitive times its paired
second-kind form uses only the leading terms. The bilinear relation
is applied to classes, with no squared integral of a form with poles. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1500000
open Complex (I)
open PeriodHodge (Cohom)

/-- Coefficient of the common factor −2 (1 − t⁸)⁻¹ᐟ². -/
def atInfinity (n : ℕ) : ℂ := -2 * (n.centralBinom : ℂ) / 4^n
def powerAt (h n : ℕ) : ℤ := 2 - 2*(h:ℤ) + 8*n

theorem no_residue (h n : ℕ) : powerAt h n ≠ -1 := by
  unfold powerAt
  omega

/-- Coefficient of t⁻¹ in the primitive of ωⱼ times ω_{3−j}. -/
def residue (j : ℕ) : ℂ :=
  ∑' p : ℕ × ℕ, if powerAt j p.1 + 1 + powerAt (3-j) p.2 = -1
    then atInfinity p.1 / ((powerAt j p.1 : ℂ) + 1) * atInfinity p.2 else 0

theorem residue_eq (j : ℕ) (hj : j < 2) : residue j = 4 / (3-2*(j:ℂ)) := by
  unfold residue
  rw [tsum_eq_single (0,0)]
  · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
      norm_num [powerAt,atInfinity]
  · rintro ⟨n,m⟩ h
    apply if_neg
    simp only [powerAt]
    intro e
    apply h
    have a : n = 0 := by omega
    have b : m = 0 := by omega
    rw [a,b]

def cupForm (x y : Cohom) : ℂ :=
  (x.1 0 * y.2 0 + x.1 1 * y.2 1) - (y.1 0 * x.2 0 + y.1 1 * x.2 1)

/-- Divide the cohomological rotation by its first character.
In the two conjugate coordinates the relative weights are −i and −1. -/
def rotate (x : Cohom) : Cohom :=
  ((fun i => (if i = 0 then 1 else I) * x.1 i),
   (fun i => (if i = 0 then -I else -1) * x.2 i))

/-- Coordinates of the four reference classes in the normalized Hodge
basis. The same positive rescaling for the first two forms is absorbed
in scale. The second-kind pairing uses probability area normalization. -/
structure Monic (S : ℝ) where
  form : ℕ → Cohom
  scale : ℂ
  size : ‖scale‖^2 = S
  zero : form 0 = (Pi.single 0 scale, 0)
  one : form 1 = (Pi.single 1 scale, 0)
  rotation : ∀ h < 4, rotate (form h) = (I^h) • form h
  bilinear : ∀ j < 2,
    ‖cupForm (form j) (form (3-j))‖ = 2*Real.pi*‖residue j‖/(8*Real.pi)

namespace Monic
variable {S : ℝ} (m : Monic S)

private theorem vanish {x a b : ℂ} (e : a * x = b * x) (d : a ≠ b) : x = 0 :=
  (mul_eq_zero.mp (show (a-b)*x = 0 by rw [sub_mul,e,sub_self])).resolve_left
    (sub_ne_zero.mpr d)

private theorem diff {a b : ℂ} (h : a.im ≠ b.im) : a ≠ b :=
  fun e => h (congrArg Complex.im e)

/-- Identifying the relevant coordinate does not use any integral of
a pointwise product with the conjugate of a singular representative. -/
theorem second : m.form 2 = (0,Pi.single 1 ((m.form 2).2 1)) := by
  have a := m.rotation 2 (by decide)
  rw [Complex.I_sq] at a
  have top (i : Fin 2) : (if i = 0 then 1 else I) * (m.form 2).1 i =
      (-1:ℂ) * (m.form 2).1 i := congrArg (fun x : Cohom => x.1 i) a
  have b : -I * (m.form 2).2 0 = (-1:ℂ) * (m.form 2).2 0 :=
    congrArg (fun x : Cohom => x.2 0) a
  refine Prod.ext ?_ ?_
  · funext i
    exact vanish (top i) (by
      fin_cases i
      · norm_num
      · apply diff
        norm_num)
  · funext i
    have v := vanish b (diff (by simp))
    fin_cases i <;> simp [Pi.single_apply,v]

theorem third : m.form 3 = (0,Pi.single 0 ((m.form 3).2 0)) := by
  have a := m.rotation 3 (by decide)
  rw [show I^3 = -I by rw [pow_succ,Complex.I_sq,neg_one_mul]] at a
  have top (i : Fin 2) : (if i = 0 then 1 else I) * (m.form 3).1 i =
      -I * (m.form 3).1 i := congrArg (fun x : Cohom => x.1 i) a
  have b : (-1:ℂ) * (m.form 3).2 1 = -I * (m.form 3).2 1 :=
    congrArg (fun x : Cohom => x.2 1) a
  refine Prod.ext ?_ ?_
  · funext i
    exact vanish (top i) (by fin_cases i <;> apply diff <;> norm_num)
  · funext i
    have v := vanish b (diff (by simp))
    fin_cases i <;> simp [Pi.single_apply,v]

theorem pairings :
    ‖m.scale‖ * ‖(m.form 3).2 0‖ = 1/3 ∧ ‖m.scale‖ * ‖(m.form 2).2 1‖ = 1 := by
  have a := m.bilinear 0 (by decide)
  have b := m.bilinear 1 (by decide)
  rw [m.zero,residue_eq 0 (by decide)] at a
  rw [m.one,residue_eq 1 (by decide)] at b
  have hn := Real.pi_pos.ne'
  norm_num [cupForm,Pi.single_apply,norm_mul,norm_div,Complex.norm_ofNat] at a b
  constructor
  · rw [a]
    field_simp
    ring
  · rw [b]
    field_simp
    ring

#print axioms residue_eq
#print axioms second
#print axioms third
#print axioms pairings
end Monic
end
end Bolza.PC
