import FifteenSeries

/-! # Ordered convergence suffices for the crossing equations

An eventual sign of each polynomial suffices. The signed mixed term
need not have a fixed sign. We separate its partial sums before
passing from ordered convergence to unconditional sums. -/

namespace Bolza.Crossing
open Filter Topology Finset

private theorem tail_hasSum {u : ℕ → ℝ} {s : ℝ}
    (hu : ∀ᶠ k in atTop, 0 ≤ u k)
    (h : Tendsto (fun n => ∑ k ∈ range n, u k) atTop (𝓝 s)) : HasSum u s := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 hu
  apply (hasSum_nat_add_iff' m).mp
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => hm (n + m) (Nat.le_add_left _ _)) _).mpr
  apply (((tendsto_add_atTop_iff_nat m).mpr h).sub
    (tendsto_const_nhds (x := ∑ k ∈ range m, u k))).congr'
  filter_upwards with n
  rw [Nat.add_comm n m, sum_range_add, add_sub_cancel_left]
  exact sum_congr rfl fun k _ => by rw [Nat.add_comm k m]

theorem weighted_hasSum {σ w : ℕ → ℝ} {f : ℝ → ℝ} {s : ℝ}
    (hs : Tendsto σ atTop atTop) (hw : ∀ k, 0 ≤ w k)
    (hf : (∀ᶠ x in atTop, 0 ≤ f x) ∨ (∀ᶠ x in atTop, f x ≤ 0))
    (h : Tendsto (fun n => ∑ k ∈ range n, f (σ k) * w k) atTop (𝓝 s)) :
    HasSum (fun k => f (σ k) * w k) s := by
  rcases hf with hp|hn
  · exact tail_hasSum ((hs.eventually hp).mono fun k hk => mul_nonneg hk (hw k)) h
  · have hneg : HasSum (fun k => -(f (σ k) * w k)) (-s) := by
      apply tail_hasSum ((hs.eventually hn).mono fun k hk =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hk (hw k)))
      simpa only [sum_neg_distrib] using h.neg
    simpa only [neg_neg] using hneg.neg

structure Ordered (F : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (d : ℝ) (σ Q T : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ H i
  lower : ∀ k, d ≤ σ k
  unbounded : Tendsto σ atTop atTop
  q_nonneg : ∀ k, 0 ≤ Q k
  t_nonneg : ∀ k, 0 ≤ T k
  mixed : ∀ i, i < 40 →
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) * (Q k - T k / 2)) atTop (𝓝 (H i - F i 0))
  trace : ∀ i, i < 40 →
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) * T k) atTop (𝓝 ((eps i : ℝ) * H i))

theorem Ordered.series {F : ℕ → ℝ → ℝ} {H σ Q T : ℕ → ℝ} {d : ℝ}
    (a : Ordered F H d σ Q T)
    (hf : ∀ i, i < 40 → (∀ᶠ x in atTop, 0 ≤ F i x) ∨ (∀ᶠ x in atTop, F i x ≤ 0)) :
    Series F H d σ Q T where
  nonneg := a.nonneg
  lower := a.lower
  q_nonneg := a.q_nonneg
  t_nonneg := a.t_nonneg
  trace i hi := weighted_hasSum a.unbounded a.t_nonneg (hf i hi) (a.trace i hi)
  mixed i hi := by
    have ht := weighted_hasSum a.unbounded a.t_nonneg (hf i hi) (a.trace i hi)
    have hq : HasSum (fun k => F i (σ k) * Q k) (H i - F i 0 + (eps i : ℝ) * H i / 2) := by
      apply weighted_hasSum a.unbounded a.q_nonneg (hf i hi)
      apply ((a.mixed i hi).add ((a.trace i hi).div_const 2)).congr'
      filter_upwards with n
      rw [Finset.sum_div, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    apply Summable.hasSum_iff_tendsto_nat _ |>.mpr (a.mixed i hi)
    simpa only [mul_sub, ← mul_div_assoc] using hq.summable.sub (ht.div_const 2).summable

#print axioms Ordered.series
end Bolza.Crossing
