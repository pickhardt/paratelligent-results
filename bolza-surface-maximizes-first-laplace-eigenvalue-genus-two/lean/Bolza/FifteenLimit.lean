import FifteenBasis
import FifteenOrdered

/-! # Convergence without an absolute-summability assumption

After division by x^i, each Newton summand of order below i tends
to zero. Thus the sign of the leading coefficient is eventually
the sign of the whole polynomial. This is enough to promote ordered
spectral sums to unconditional sums for the two nonnegative channels.
-/
namespace Bolza.Crossing
open Filter Topology Finset
set_option maxHeartbeats 1800000

theorem product_limit (a : ℕ) :
    Tendsto (fun x : ℝ => (∏ k ∈ range a, node k x) / x^a) atTop (𝓝 1) := by
  have h (k : ℕ) (_ : k ∈ range a) :
      Tendsto (fun x : ℝ => node k x / x) atTop (𝓝 1) := by
    have e := (tendsto_const_nhds (x := (k:ℝ)*(k+1))).div_atTop
      (tendsto_id (x := (atTop : Filter ℝ)))
    have g := (tendsto_const_nhds (x := (1:ℝ))).add e
    rw [add_zero] at g
    apply g.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [id_eq, node, add_div, div_self hx.ne']
  simpa only [prod_div_distrib, prod_const, card_range, one_pow] using
    tendsto_finset_prod (a := fun _ => (1:ℝ)) (range a) h

theorem basis_limit (i : ℕ) :
    Tendsto (fun x : ℝ => F i x / x^i) atTop (𝓝 (weight i i)) := by
  have h (a : ℕ) (ha : a ∈ range (i+1)) :
      Tendsto (fun x : ℝ => weight i a * (∏ k ∈ range a, node k x) / x^i)
        atTop (𝓝 (if a = i then weight i i else 0)) := by
    have h' := (tendsto_const_nhds (x := weight i a)).mul (product_limit a)
    rw [mul_one] at h'
    split
    · next e => subst a; simpa only [← mul_div_assoc] using h'
    · next e =>
        have le := Nat.le_of_lt_succ (mem_range.mp ha)
        apply (h'.div_atTop (tendsto_pow_atTop (by omega : i-a ≠ 0))).congr'
        filter_upwards with x
        rw [← mul_div_assoc, div_div, ← pow_add, Nat.add_sub_of_le le]
  have b := tendsto_finset_sum (a := fun a => if a = i then weight i i else 0) (range (i+1)) h
  simpa only [expandF, sum_div, sum_ite_eq', mem_range, Nat.lt_succ_self, if_true] using b

theorem diagonal (i : ℕ) : weight i i = (-1:ℝ)^i / (i.factorial:ℝ)^2 := by
  simp [weight]

theorem fixed_sign (i : ℕ) :
    (∀ᶠ x in atTop, 0 ≤ F i x) ∨ (∀ᶠ x in atTop, F i x ≤ 0) := by
  have h : weight i i ≠ 0 := by
    rw [diagonal]
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos i).ne'))
  rcases lt_or_gt_of_ne h with h|h
  · right
    filter_upwards [(basis_limit i).eventually (gt_mem_nhds h), eventually_gt_atTop (0:ℝ)] with x e hx
    exact le_of_lt (by simpa using (div_lt_iff₀ (pow_pos hx i)).mp e)
  · left
    filter_upwards [(basis_limit i).eventually (lt_mem_nhds h), eventually_gt_atTop (0:ℝ)] with x e hx
    exact le_of_lt (by simpa using (lt_div_iff₀ (pow_pos hx i)).mp e)

theorem Ordered.moments {H σ Q T : ℕ → ℝ} {d : ℝ} (a : Ordered F H d σ Q T) :
    Equations F H d (atoms σ Q) (atoms σ T) :=
  (a.series fun i _ => fixed_sign i).equations

#print axioms Ordered.moments
end Bolza.Crossing
