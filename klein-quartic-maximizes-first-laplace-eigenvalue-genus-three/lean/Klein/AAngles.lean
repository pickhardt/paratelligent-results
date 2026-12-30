import ARound

/-! # Angle defect of a triangulated disk
The zero-area triangle is allowed. A hexagonal disk uses a strict
defect and the regular-polygon isoperimetric inequality. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

structure Fan (n : ℕ) (turn : ℝ) where
  angle : Fin (n-2) → ℝ
  bound : ∀ i, angle i ≤ π
  interior : ∑ i, angle i = n*π - turn

namespace Fan
variable {n : ℕ} {turn : ℝ} (f : Fan n turn)

def area := ∑ i, (π - f.angle i)

theorem defect (h : 2 ≤ n) : f.area = turn - 2*π := by
  rw [area,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,f.interior,
    Nat.cast_sub h,Nat.cast_ofNat]
  ring

theorem positive : 0 ≤ f.area :=
  sum_nonneg fun i _ => sub_nonneg.mpr (f.bound i)

include f in
theorem nonneg (h : 2 ≤ n) : 0 ≤ turn - 2*π := (f.defect h) ▸ f.positive

def regular (P : ℝ) := 4*π - 12*arcsin (cos (π/6) / cosh (P/12))

def cap {P : ℝ} (u : Fan 6 turn)
    (p : 0 < u.area) (k : u.area ≤ regular P) : Cap P turn := by
  have a : 0 ≤ cos (π/6) := by rw [cos_pi_div_six]; positivity
  have b := div_nonneg a (cosh_pos (P/12)).le
  have g := (div_le_one (cosh_pos (P/12))).mpr ((cos_le_one (π/6)).trans (one_le_cosh _))
  rw [u.defect (by decide)] at p k
  refine ⟨arcsin (cos (π/6) / cosh (P/12)),arcsin_nonneg.mpr b,p,?_,?_⟩
  · rw [sin_arcsin (by linarith only [b]) g,div_mul_cancel₀ _ (cosh_pos _).ne']
  · unfold regular at k; linarith only [k]

#print axioms cap
end Fan
end
end Klein.Primitive.Lifted.Darts
