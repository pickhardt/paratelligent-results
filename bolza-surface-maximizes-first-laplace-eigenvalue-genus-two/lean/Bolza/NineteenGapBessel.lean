import EighteenModes

/-! # Finite projections of gradients

The derivatives in the variational definition live in chosen orthonormal
frames. This argument uses only the scalar products of their coordinates,
so no global measurable frame needs to be chosen. -/
namespace Bolza.Quasi.Energy
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

private theorem estimate (g : ℂ) (V : ℕ → ℂ) (a : ℕ → ℝ) (s : Finset ℕ) :
    (∑ i ∈ s, a i * (2 * ⟪V i, g⟫_ℝ - ∑ j ∈ s, a j * ⟪V i, V j⟫_ℝ)) ≤ ‖g‖^2 := by
  let v := ∑ i ∈ s, a i • V i
  have id : (∑ i ∈ s, a i * (2 * ⟪V i, g⟫_ℝ - ∑ j ∈ s, a j * ⟪V i, V j⟫_ℝ)) =
      2 * ⟪v,g⟫_ℝ - ⟪v,v⟫_ℝ := by
    have expand (y : ℂ) : ⟪v,y⟫_ℝ = ∑ i ∈ s, a i * ⟪V i,y⟫_ℝ := by
      simp only [v,sum_inner,real_inner_smul_left]
    rw [expand g,expand v,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v,inner_sum,real_inner_smul_right]
    ring
  rw [id,real_inner_self_eq_norm_sq]
  have h := sq_nonneg ‖v-g‖
  rw [norm_sub_sq_real] at h
  linarith

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem finite_bound (g : X → ℂ) (V : ℕ → X → ℂ) (a lam : ℕ → ℝ)
    (energy : Integrable (fun x => ‖g x‖^2) μ)
    (test : ∀ i, Integrable (fun x => ⟪V i x, g x⟫_ℝ) μ ∧
      (∫ x, ⟪V i x, g x⟫_ℝ ∂μ) = lam i * a i)
    (gram : ∀ i j, Integrable (fun x => ⟪V i x, V j x⟫_ℝ) μ ∧
      (∫ x, ⟪V i x, V j x⟫_ℝ ∂μ) = if i = j then lam i else 0)
    (s : Finset ℕ) :
    (∑ i ∈ s, lam i * (a i)^2) ≤ ∫ x, ‖g x‖^2 ∂μ := by
  let q (i j : ℕ) (x : X) := a j * ⟪V i x,V j x⟫_ℝ
  let f (i : ℕ) (x : X) := a i * (2 * ⟪V i x,g x⟫_ℝ - ∑ j ∈ s, q i j x)
  have iq (i j : ℕ) (_ : j ∈ s) : Integrable (q i j) μ :=
    (gram i j).1.const_mul (a j)
  have iq' (i : ℕ) := integrable_finset_sum s (iq i)
  have ff (i : ℕ) (_ : i ∈ s) : Integrable (f i) μ :=
    (((test i).1.const_mul 2).sub (iq' i)).const_mul (a i)
  have qsum (i : ℕ) (hi : i ∈ s) : (∫ x, ∑ j ∈ s, q i j x ∂μ) = a i * lam i := by
    rw [integral_finset_sum s (iq i)]
    calc
      _ = ∑ j ∈ s, if i = j then a j * lam i else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        unfold q
        rw [integral_const_mul, (gram i j).2]
        split <;> simp
      _ = _ := Finset.sum_ite_eq_of_mem s i (fun j => a j * lam i) hi
  have eq (i : ℕ) (hi : i ∈ s) : (∫ x, f i x ∂μ) = lam i * (a i)^2 := by
    unfold f
    rw [integral_const_mul, integral_sub ((test i).1.const_mul 2) (iq' i),integral_const_mul,
      (test i).2, qsum i hi]
    ring
  have h : (∫ x, ∑ i ∈ s, f i x ∂μ) ≤ ∫ x, ‖g x‖^2 ∂μ :=
    integral_mono (integrable_finset_sum s ff) energy
      (fun x => estimate (g x) (fun i => V i x) a s)
  rw [integral_finset_sum s ff, Finset.sum_congr rfl eq] at h
  exact h

theorem series_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : Spectrum H) (v : H) (lam : ℕ → ℝ) (ordered : Monotone lam)
    (E : ℝ) (finite : ∀ s : Finset ℕ, (∑ i ∈ s, lam i * ⟪b.fn (i+1),v⟫_ℝ ^ 2) ≤ E) :
    lam 0 * (‖v‖^2 - ⟪b.fn 0,v⟫_ℝ ^ 2) ≤ E := by
  have total : HasSum (fun i => ⟪b.fn i,v⟫_ℝ ^ 2) (‖v‖^2) := by
    have p := (b.complete v).mapL (innerSL ℝ v)
    convert p using 1
    · ext i
      simp only [Function.comp_apply,innerSL_apply,real_inner_smul_right]
      rw [real_inner_comm v (b.fn i),sq]
    · rw [innerSL_apply, real_inner_self_eq_norm_sq]
  have pos := (hasSum_nat_add_iff' 1).mpr total
  rw [Finset.sum_range_one] at pos
  apply le_of_tendsto (pos.mul_left (lam 0)).tendsto_sum_nat
  filter_upwards with n
  exact (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (ordered (Nat.zero_le i)) (sq_nonneg ⟪b.fn (i+1),v⟫_ℝ))).trans (finite _)

#print axioms finite_bound
#print axioms series_bound
end
end Bolza.Quasi.Energy
