import QDMeromorphic
import QHRealize

/-! Cyclic Fourier moments on the seven-sheeted affine chart. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 28000

def mon (j : Fin 7) (y z : ℂ) := ![1,y,z,y^2,y*z,z^2,z/y] j

def moment (H : Triple → ℂ) (w : ℂ) (j : Fin 7) (y z : ℂ) :=
  ∑ k : Fin 7, H ![1,w^k.val*y, ((w^k.val)⁻¹)^2*z] /
    mon j (w^k.val*y) (((w^k.val)⁻¹)^2*z)

private theorem primitive {w : ℂ} (hw : w^7 = 1) (ne : w ≠ 1)
    {k : Fin 7} (h : k ≠ 0) : w^k.val ≠ 1 := by
  have inv : ∀ l : Fin 7, l ≠ 0 → ∃ j n : Fin 7, l.val * j.val = 7 * n.val + 1 := by decide
  obtain ⟨j,n,e⟩ := inv k h
  intro a
  apply ne
  have p := congrArg (fun i : ℕ => w^i) e
  simpa [pow_add,pow_mul,a,hw] using p.symm

private theorem geom_seven {t : ℂ} (h : t^7=1) (n : t ≠ 1) :
    ∑ j : Fin 7, t^j.val = 0 := by
  suffices (∑ j : Fin 7, t^j.val) * (t-1) = 0 from
    (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr n)
  simp [Fin.sum_univ_succ, -mul_eq_zero]
  linear_combination h

private theorem seventh {w u : ℂ} (hw : w^7 = 1) (ne : w ≠ 1) (hu : u^7=1) :
    ∃ j : Fin 7, w^j.val = u := by
  have un : u ≠ 0 := by intro e; simp [e] at hu
  by_contra! n
  have g : (∑ k : Fin 7, ∑ j : Fin 7, (w^j.val/u)^k.val) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero (fun j _ => geom_seven ?_ ?_)
    · rw [div_pow,pow_right_comm w j.val,hw,hu,one_pow,div_one]
    · exact fun e => n j ((div_eq_one_iff_eq un).mp e)
  rw [sum_eq_single (0:Fin 7)] at g
  · norm_num at g
  · intro k _ kn
    simp_rw [div_pow, pow_right_comm w _ k.val, ← sum_div]
    rw [geom_seven (by rw [pow_right_comm w k.val,hw,one_pow]) (primitive hw ne kn),zero_div]
  · simp

theorem moment_same (H : Triple → ℂ) (w : ℂ) (hw : w^7=1) (ne : w ≠ 1)
    (j : Fin 7) (y z v s : ℂ) (hy : y ≠ 0) (hz : z ≠ 0) (a : v^7=y^7) (b : v^2*s=y^2*z) :
    moment H w j y z = moment H w j v s := by
  have wn : w ≠ 0 := by intro e; simp [e] at hw
  obtain ⟨r,e⟩ := seventh hw ne (u:=v/y) (by rw [div_pow,a,div_self (pow_ne_zero 7 hy)])
  have v' : v = w^r.val*y := ((eq_div_iff hy).mp e).symm
  have vn : v ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide),zero_mul] at b
    exact mul_ne_zero (pow_ne_zero 2 hy) hz b.symm
  have s' : s = ((w^r.val)⁻¹)^2*z := by
    apply mul_left_cancel₀ (pow_ne_zero 2 vn)
    rw [b,v']
    field_simp
    ring
  unfold moment
  symm
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ (fun k => ?_)
  have ew : w^(k+r).val = w^k.val*w^r.val := by
    rw [Fin.val_add,← pow_add,←pow_eq_pow_mod _ hw]
  change _ = H ![1,w^(k+r).val*y, ((w^(k+r).val)⁻¹)^2*z] /
    mon j (w^(k+r).val*y) (((w^(k+r).val)⁻¹)^2*z)
  rw [ew,v',s',mul_inv,mul_pow,mul_assoc,mul_assoc]

#print axioms moment_same

private theorem fourier_sum (A t y z : ℂ) (ht : t^7 = 1) (hy : y ≠ 0) (hz : z ≠ 0) :
    (∑ j : Fin 7, mon j y z * (A / mon j (t*y) ((t⁻¹)^2*z))) = A * ∑ j : Fin 7, t^j.val := by
  have tn : t ≠ 0 := by intro e; simp [e] at ht
  have a : t⁻¹ = t^6 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination ht
  have b : (t⁻¹)^2 = t^5 := by
    rw [inv_pow]
    apply inv_eq_of_mul_eq_one_right
    linear_combination ht
  let m : Fin 7 → ℂ := ![1,t⁻¹,t^2,(t⁻¹)^2,t,t^4,t^3]
  have p (j : Fin 7) : mon j y z = m j * mon j (t*y) ((t⁻¹)^2*z) := by
    fin_cases j <;> simp [mon,m] <;> field_simp <;> ring
  have n (j : Fin 7) : mon j (t*y) ((t⁻¹)^2*z) ≠ 0 := by
    fin_cases j <;> simp [mon,hy,hz,tn]
  rw [mul_sum]
  calc
    _ = ∑ j : Fin 7, A * m j := by
      apply sum_congr rfl
      intro j _
      rw [p,mul_assoc,mul_div_cancel₀ _ (n j),mul_comm]
    _ = _ := by
      simp [m, Fin.sum_univ_succ]
      rw [← inv_pow,b,a]
      ring

theorem moment_zero (H : Triple → ℂ) (w : ℂ) (hw : w^7=1) (ne : w ≠ 1)
    (y z : ℂ) (hy : y ≠ 0) (hz : z ≠ 0) (h : ∀ j, moment H w j y z=0) :
    H ![1,y,z] = 0 := by
  have s : (∑ j : Fin 7, mon j y z * moment H w j y z) = 0 := by simp [h]
  unfold moment at s
  simp_rw [mul_sum] at s
  rw [sum_comm,sum_eq_single (0:Fin 7)] at s
  · rw [fourier_sum _ _ _ _ (by simp) hy hz] at s
    simpa using s
  · intro k _ kn
    have u : (w^k.val)^7=1 := by rw [pow_right_comm,hw,one_pow]
    rw [fourier_sum _ _ _ _ u hy hz,geom_seven u (primitive hw ne kn),mul_zero]
  · simp

#print axioms moment_zero
end
end Klein.Stability.Tiles.Triangulation
