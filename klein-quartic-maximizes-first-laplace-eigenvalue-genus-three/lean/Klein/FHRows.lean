import HSpectral

/-!
# The three trace tests with a direct systole estimate

The primitive length lower bound has two uses. Repeated orbits have
nonpositive weight, and each primitive weight is at most one.
Neither step needs information about the normal exponential map.
-/
namespace Klein
open Finset Signs Quad
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

structure ShortTest (lam l : ℕ → ℝ) where
  sorted : Monotone l
  ordered : Monotone lam
  sys : ∀ i, 3.92932 < l i
  N : ℕ
  enough : 19 ≤ N
  last : 4.19 ≤ l N
  formula : TraceFormula lam l

variable {lam l : ℕ → ℝ} {u w : ℝ → ℝ} {I r : ℝ}

theorem Selberg.truncate_short (a : Selberg lam l u w (2.56*I)) (t : ShortTest lam l)
    (h : ClusterData lam) (b : WeightBounds w r)
    (pos : ∀ x, G ≤ x → 0 ≤ u x) :
    u 0 + (∑ i ∈ range 8, u (lam i)) - 2.56*I ≤ ∑ i ∈ range t.N, w (l i) := by
  have h1 : 0 ≤ ∑' i : ℕ, u (lam (i+8)) := by
    apply tsum_nonneg
    intro i
    exact pos _ ((h.gap 0 (by decide)).trans (t.ordered (Nat.zero_le _)))
  have h2 : (∑' i : ℕ, w (l (i+t.N))) ≤ 0 := by
    apply tsum_nonpos
    intro i
    exact b.past _ (b.cutoff.trans (t.last.trans (t.sorted (Nat.le_add_left _ _))))
  have h3 : (∑' p, iterates l w p) ≤ 0 := by
    apply tsum_nonpos
    intro p
    unfold iterates
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply b.past
    have nn : 0 ≤ (p.2:ℝ)*l p.1 :=
      mul_nonneg (by positivity) (by linarith [t.sys p.1])
    linarith only [t.sys p.1,nn,b.cutoff]
  have e := a.identity
  rw [← a.spectrum.sum_add_tsum_nat_add 8, ← a.primitive.sum_add_tsum_nat_add t.N] at e
  linarith only [e,h1,h2,h3]

def Selberg.row_short (a : Selberg lam l u w (2.56*I)) (t : ShortTest lam l) (h : ClusterData lam)
    (b : WeightBounds w r) (pos : ∀ x, G ≤ x → 0 ≤ u x)
    {z g c m : ℝ} (hc : 0 ≤ c) (zero : z ≤ u 0)
    (lower : ∀ x, G ≤ x → x ≤ G+0.0142 → g-c*(x-G) ≤ u x)
    (bound : I ≤ m) (target : ℝ) (numeric : target < z+8*g-0.0142*c-2.56*m) :
    Row l r target where
  w i := w (l i)
  N := t.N
  enough := t.enough
  cap i := b.atMost le_rfl (t.sys i).le (by norm_num) b.start
  tail _ e := b.past _ e
  lower := by
    have small := cluster h
    have s : (∑ i ∈ range 8, (g - c*(lam i-G))) ≤ ∑ i ∈ range 8, u (lam i) := by
      apply sum_le_sum
      intro i hi
      apply lower _ (h.gap i (mem_range.mp hi))
      have q : lam i-G ≤ excess lam :=
        single_le_sum (f := fun j => lam j-G)
          (fun j hj => sub_nonneg.mpr (h.gap j (mem_range.mp hj))) hi
      linarith
    rw [sum_sub_distrib,scaleSum,sum_const,card_range,nsmul_eq_mul] at s
    norm_num at s
    unfold excess at small
    norm_num at small
    linarith only [a.truncate_short t h b pos,zero,bound,s,numeric,mul_le_mul_of_nonneg_left small.le hc]

noncomputable def rowsOfShort (a : ShortTest lam l) (h : ClusterData lam) : Rows l where
  sorted := a.sorted
  a := (specializeTrace a.formula (D:=D409) (by decide) fourier409).row_short a h wt409 positive409 (c:=169) (by norm_num) zero409 lower409 int409 16.51 (by norm_num)
  b := (specializeTrace a.formula (D:=D412) (by decide) fourier412).row_short a h wt412 positive412 (c:=143) (by norm_num) zero412 lower412 int412 17.15 (by norm_num)
  c := (specializeTrace a.formula (D:=D419) (by decide) fourier419).row_short a h wt419 positive419 (c:=105) (by norm_num) zero419 lower419 int419 18.09 (by norm_num)
  a400 _ e := wt409.atMost (by norm_num) e (by norm_num) Quad.a400
  a404 _ e := wt409.atMost (by norm_num) e (by norm_num) Quad.a404
  b400 _ e := wt412.atMost (by norm_num) e (by norm_num) Quad.b400
  b408 _ e := wt412.atMost (by norm_num) e (by norm_num) Quad.b408

/-- A spectral gap, the crossing identities and the Selberg formula
give the three rows whenever the systole clears the cutoff. -/
def rows_of_sys (ordered : Monotone lam) (sorted : Monotone l)
    (crossing : KMP.Data lam) (selberg : StandardTrace lam l)
    (sys : ∀ i, 3.92932 < l i) (h : G ≤ lam 0) : Rows l := by
  let last := selberg.length_unbounded (fun i => by linarith only [sys i]) 4.19
  let t : ShortTest lam l :=
    ⟨sorted, ordered, sys, max 19 last.choose, le_max_left _ _,
      last.choose_spec.trans (sorted (le_max_right _ _)), selberg.formula⟩
  let f := crossing.crossing.entries.crossing.frame ordered h selberg.spectral_unbounded
  exact rowsOfShort t (SpectralFrame.data ordered h f)

#print axioms rows_of_sys
end
end Klein
