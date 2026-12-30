import QuadMono

/-! Individual weight caps at the systolic threshold and intermediate
points. Taylor sums are applied to the two exponentials in the denominator. -/
namespace Klein.Quad
open Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

def argZ (T : ℤ) : Poly := [64000*T^2]
def argPlus (T : ℤ) : Poly := [32000*T^2+5000000000*T]
def argMinus (T : ℤ) : Poly := [32000*T^2-5000000000*T]

def valueP (g : Poly) (D T Y : ℤ) : Poly :=
  plus (sc (Y*250662827*D*S^g.length)
    (plus (partialP (argPlus T) 32) (sc (-1) (upperP (argMinus T) 32))))
    (sc (-(1600000*T*R 32)) (compose (argZ T) g))

private theorem cap {t y d a b r s e f : ℝ} (hy : 0 ≤ y)
    (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (he : 0 < e) (hf : 0 < f)
    (row : 0 ≤ y*250662827*d*s*a + -(1600000*t*r)*(s*b))
    (bound : a ≤ r*(2*e*f)) :
    t/100000 * (4/5) / sqrt (2*π) * (b/d) / e / f ≤ y/1000 := by
  have q : 2.50662827 ≤ sqrt (2*π) := by
    apply le_sqrt_of_sq_le; linarith only [pi_gt_d20]
  have sp : 0 < sqrt (2*π) := by linarith
  rw [div_le_iff₀ hf, div_le_iff₀ he, div_mul_div_comm, div_le_iff₀ (mul_pos sp hd)]
  apply le_of_mul_le_mul_left _ (mul_pos hr hs)
  linarith only [row, mul_le_mul_of_nonneg_left bound (show 0 ≤ y*d*s by positivity),
    mul_le_mul_of_nonneg_left q (show 0 ≤ y*d*s*r*e*f by positivity)]

theorem weightCap {g : Poly} {D T Y : ℤ} (hd : 0 < D) (ht : 300000 ≤ T)
    (hu : T ≤ 420000) (hy : 0 ≤ Y) (ok : Signs.check 0 (valueP g D T Y) = true) :
    weight g D (T/100000) ≤ (Y:ℝ)/1000 := by
  let t := (T:ℝ)/100000
  let u := 16/25*t^2/2
  have lo : 3 ≤ t := by unfold t; linarith only [show (300000:ℝ) ≤ T by exact_mod_cast ht]
  have hi : t ≤ 4.2 := by unfold t; linarith only [show (T:ℝ) ≤ 420000 by exact_mod_cast hu]
  have hz : ev (argZ T) 0 / S = 16/25*t^2 := by norm_num [argZ,ev,S,t]; ring
  have hp : ev (argPlus T) 0 / S = u+t/2 := by norm_num [argPlus,ev,S,u,t]; ring
  have hm : ev (argMinus T) 0 / S = u-t/2 := by norm_num [argMinus,ev,S,u,t]; ring
  have a := pos ok (le_refl (0:ℝ))
  rw [valueP,evalPlus,evalSc,evalPlus,evalSc,evalSc,evalCompose,hz] at a
  push_cast at a
  have low : ev (partialP (argPlus T) 32) 0 ≤ (R 32:ℝ)*exp (u+t/2) := by
    rw [evalPartial,hp]
    exact mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by unfold u; nlinarith) _) (rPos _).le
  have high := majorant (argMinus T) 32 0 ⟨16,rfl⟩ (by
    rw [hm]; norm_num; rw [div_le_iff₀ (by norm_num),abs_le]
    unfold u; constructor <;> nlinarith)
  rw [hm] at high
  have factor : exp (u+t/2) - exp (u-t/2) = 2 * exp u * sinh (t/2) := by
    rw [sub_eq_add_neg u, exp_add, exp_add, sinh_eq]; ring
  apply cap (by exact_mod_cast hy) (by exact_mod_cast hd) (rPos _) (pow_pos sPos _)
    (exp_pos _) (sinh_pos_iff.mpr (show (0:ℝ) < t/2 by linarith)) a
  change _ ≤ (R 32:ℝ) * (2 * exp u * sinh (t/2))
  rw [← factor]
  linarith only [low,high]

theorem start409 : weight g409 gD409 3.92932 ≤ 1 := by
  have h := weightCap (g:=g409) (D:=gD409) (T:=392932) (Y:=1000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem start412 : weight g412 gD412 3.92932 ≤ 1 := by
  have h := weightCap (g:=g412) (D:=gD412) (T:=392932) (Y:=1000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem start419 : weight g419 gD419 3.92932 ≤ 1 := by
  have h := weightCap (g:=g419) (D:=gD419) (T:=392932) (Y:=1000)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem a400 : weight g409 gD409 4 ≤ 0.470 := by
  have h := weightCap (g:=g409) (D:=gD409) (T:=400000) (Y:=470)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem a404 : weight g409 gD409 4.04 ≤ 0.234 := by
  have h := weightCap (g:=g409) (D:=gD409) (T:=404000) (Y:=234)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem b400 : weight g412 gD412 4 ≤ 0.526 := by
  have h := weightCap (g:=g412) (D:=gD412) (T:=400000) (Y:=526)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem b408 : weight g412 gD412 4.08 ≤ 0.142 := by
  have h := weightCap (g:=g412) (D:=gD412) (T:=408000) (Y:=142)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h
end Klein.Quad
