import EighteenModesGram

/-! # Orthogonality of the two auxiliary components by rotation and reflection

The square of the rotation fixes both auxiliary modes, while negating
two first components. The reflection supplies the missing third one.
On the quartet the fourth power acts as minus the identity.
-/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem opposed (A : H ≃ₗᵢ[ℝ] H) (x y : H) (hx : A x = -x) (hy : A y = y) :
    ⟪x,y⟫_ℝ = 0 := by
  have f := A.inner_map_map x y
  rw [hx,hy,inner_neg_left] at f
  linarith only [f]

private theorem opposed_twice (A : H ≃ₗᵢ[ℝ] H) (x y : H)
    (hx : A (A x) = -x) (hy : A (A y) = y) : ⟪x,y⟫_ℝ = 0 :=
  opposed (A.trans A) x y hx hy

variable {v : Fin 2 → H} (a : EAction v)
theorem EAction.fixed_twice (i : Fin 2) : a.A (a.A (v i)) = v i := by
  fin_cases i
  · exact (congrArg a.A a.a₀).trans a.a₀
  · change a.A (a.A (v 1)) = v 1
    rw [a.a₁,map_neg,a.a₁,neg_neg]

theorem EAction.orthogonal_fixed (x : H) (ha : a.A x = x) (hb : a.B x = x)
    (i : Fin 2) : ⟪x,v i⟫_ℝ = 0 := by
  have z : ⟪x,v 1⟫_ℝ = 0 := (real_inner_comm _ _).trans (opposed a.A _ _ a.a₁ ha)
  have r := a.B.inner_map_map x (v 0)
  rw [hb,a.mirror,inner_add_right,real_inner_smul_right,real_inner_smul_right,z,mul_zero,
    add_zero] at r
  have nc : a.c - 1 ≠ 0 := by
    intro e
    have t : a.c = 1 := by linarith only [e]
    have u := a.unit
    rw [t] at u
    linarith only [u,sq_pos_of_ne_zero a.nonzero]
  have h : ⟪x,v 0⟫_ℝ = 0 :=
    (mul_eq_zero.mp (show (a.c-1)*⟪x,v 0⟫_ℝ = 0 by linarith only [r])).resolve_left nc
  fin_cases i
  · exact h
  · exact z

theorem EAction.orthogonal_triple {p : Fin 3 → H} (b : TAction p)
    (ha : a.A = b.A) (hb : a.B = b.B) (hc : a.c ≠ 0) (i : Fin 2) (j : Fin 3) : ⟪p j,v i⟫_ℝ = 0 := by
  have y (k : Fin 2) : b.A (b.A (v k)) = v k := by rw [← ha,a.fixed_twice]
  have zero (k : Fin 2) : ⟪p 0,v k⟫_ℝ = 0 :=
    opposed_twice b.A _ _ (by rw [b.a₀,b.a₁]) (y k)
  have one : ⟪p 1,v i⟫_ℝ = 0 :=
    opposed_twice b.A _ _ (by rw [b.a₁,map_neg,b.a₀]) (y i)
  have y1 : a.A (p 2) = p 2 := by rw [ha,b.a₂]
  have two1 : ⟪p 2,v 1⟫_ℝ = 0 := (real_inner_comm _ _).trans (opposed a.A _ _ a.a₁ y1)
  have r := a.B.inner_map_map (p 0) (v 0)
  rw [a.mirror,hb,b.b₀,inner_neg_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,two1,mul_zero,add_zero,zero] at r
  fin_cases j
  · exact zero i
  · exact one
  · fin_cases i
    · change ⟪p 2,v 0⟫_ℝ = 0
      exact (mul_eq_zero.mp (neg_eq_zero.mp r)).resolve_left hc
    · exact two1

theorem EAction.orthogonal_quartet {p : Fin 4 → H} (b : UAction p)
    (ha : a.A.trans a.A = b.A) (i : Fin 2) (j : Fin 4) : ⟪p j,v i⟫_ℝ = 0 := by
  have hy : b.A (v i) = v i := by rw [← ha]; exact a.fixed_twice i
  apply opposed_twice b.A _ _ _ (by rw [hy,hy])
  fin_cases j
  · exact (congrArg b.A b.a₀).trans b.a₁
  · change b.A (b.A (p 1)) = -p 1
    rw [b.a₁,map_neg,b.a₀]
  · change b.A (b.A (p 2)) = -p 2
    rw [b.a₃,map_neg,b.a₂]
  · exact (congrArg b.A b.a₂).trans b.a₃

#print axioms EAction.orthogonal_fixed
#print axioms EAction.orthogonal_triple
#print axioms EAction.orthogonal_quartet
end
end Bolza.Quasi
