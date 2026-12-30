import TraceProof

/-! # The unsplit Selberg trace and its two counting consequences

The orbital term uses the primitive length in the numerator at every
iterate. We index the multiplicity by (k+1). Separating out the first
column therefore introduces precisely the factor (1/(k+2)) in
`iterates`. A single Gaussian test also detects finiteness in bounded
spectral and primitive-length windows. -/

namespace Klein
open Quad Finset Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000

def orbital (u : ℝ → ℝ) (ell : ℝ) (k : ℕ) : ℝ :=
  let t := ((k:ℝ)+1) * ell
  ell / (2*Real.pi*Real.sinh (t/2)) *
    (∫ x : ℝ, Complex.exp (-Complex.I*t*x) * (u (x^2+1/4) : ℂ)).re

def StandardTrace (lam l : ℕ → ℝ) : Prop :=
  ∀ (p : Poly) (D : ℤ), 0 < D →
    let u := spectral p D
    Summable (fun i => u (lam i)) ∧
    HasSum (fun ij : ℕ × ℕ => orbital u (l ij.1) ij.2)
      (u 0 + (∑' i, u (lam i)) - diagonal u)

theorem orbital_eq (u : ℝ → ℝ) (ell : ℝ) (k : ℕ) :
    orbital u ell k = geometric u (((k:ℝ)+1)*ell) / ((k:ℝ)+1) := by
  simp only [orbital, geometric, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [eq_div_iff (by positivity : (k:ℝ)+1 ≠ 0)]
  ring

private def splitPowers : ℕ ⊕ (ℕ × ℕ) ≃ (ℕ × ℕ) where
  toFun
    | .inl i => (i,0)
    | .inr (i,j) => (i,j+1)
  invFun
    | (i,0) => .inl i
    | (i,j+1) => .inr (i,j)
  left_inv := by rintro (i|⟨i,j⟩) <;> rfl
  right_inv := by rintro ⟨i,_|j⟩ <;> rfl

variable {lam l : ℕ → ℝ}

theorem StandardTrace.formula (f : StandardTrace lam l) : TraceFormula lam l := by
  intro p D hd
  let u := spectral p D
  let w := geometric u
  let g := (fun ij : ℕ × ℕ => orbital u (l ij.1) ij.2) ∘ splitPowers
  have h : HasSum g (u 0 + (∑' i, u (lam i)) - diagonal u) :=
    splitPowers.hasSum_iff.mpr (f p D hd).2
  have ht := h.summable.comp_injective Sum.inl_injective
  have hi := h.summable.comp_injective Sum.inr_injective
  have e := h.unique (ht.hasSum.sum hi.hasSum)
  have t : g ∘ Sum.inl = fun i => w (l i) := by
    funext i
    change orbital u (l i) 0 = _
    simp [orbital_eq, w]
  have s : g ∘ Sum.inr = iterates l w := by
    funext ij
    change orbital u (l ij.1) (ij.2+1) = _
    simp only [orbital_eq, Nat.cast_succ, add_assoc, one_add_one_eq_two, iterates, w]
  rw [t,s] at e
  exact ⟨(f p D hd).1,t ▸ ht,s ▸ hi,e⟩

private theorem constant_fourier (t : ℝ) :
    (weight [1] 1 t : ℂ) = (↑(t / (2*Real.pi*Real.sinh (t/2))) : ℂ) *
      (∫ x : ℝ, Complex.exp (-Complex.I*t*x) * (spectral [1] 1 (x^2+1/4) : ℂ)) := by
  have z : ∀ j : ℕ, j ≠ 0 → ([1] : List ℤ)[j]! = 0 := by
    intro j h
    rw [getElem!_neg _ _ (by simp; omega)]
    rfl
  apply weight_fourier [1] [1] [1] 1 1 1 _ _ t
  all_goals
    intro x
    rw [sum_eq_single 0]
    · simp [ev, getElem!_pos]
    · intro j _ hj
      simp [z j hj]
    · simp

private theorem gaussian (f : StandardTrace lam l) :
    Summable (fun i => spectral [1] 1 (lam i)) ∧ Summable (fun i => weight [1] 1 (l i)) := by
  have h := specializeTrace f.formula (by decide : (0:ℤ) < 1) constant_fourier
  exact ⟨h.spectrum,h.primitive⟩

theorem StandardTrace.spectral_unbounded (f : StandardTrace lam l) (r : ℝ) :
    ∃ n, r ≤ lam n := by
  have pos : 0 < spectral [1] 1 r := by simp [spectral, ev]; positivity
  obtain ⟨n, hn⟩ := (((gaussian f).1.tendsto_atTop_zero).eventually
    (gt_mem_nhds pos)).exists
  refine ⟨n, le_of_not_gt fun h => (not_le_of_gt hn) ?_⟩
  simp only [spectral, ev, mul_zero, add_zero, Int.cast_one, div_one]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))

theorem StandardTrace.length_unbounded (f : StandardTrace lam l) (pos : ∀ i, 0 < l i)
    (r : ℝ) : ∃ n, r ≤ l n := by
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h : 0 < weight [1] 1 R := by
    have hs := Real.sinh_pos_iff.mpr (show 0 < R/2 by positivity)
    simp only [weight,ev,mul_zero,add_zero,Int.cast_one]
    positivity
  obtain ⟨n, hn⟩ := (((gaussian f).2.tendsto_atTop_zero).eventually
    (gt_mem_nhds h)).exists
  refine ⟨n,(le_max_left r 1).trans (le_of_not_gt fun a => (not_le_of_gt hn) ?_)⟩
  apply weight_antitone (by decide) (pos n) a.le h
  intro z _ _
  norm_num [decayP,derivP,plus,sc,ev]

structure TestData (lam l : ℕ → ℝ) where
  sorted : Monotone l
  ordered : Monotone lam
  tube : Sys.Tube (lam 0) (l 0)
  selberg : StandardTrace lam l

def TestData.tests (a : TestData lam l) : Tests lam l := by
  have pos : 0 < l 0 := by
    obtain ⟨X,ms,⟨t⟩⟩ := a.tube
    exact t.lengthPos
  let h := a.selberg.length_unbounded (fun i => pos.trans_le (a.sorted (Nat.zero_le i))) 4.19
  exact ⟨a.sorted,a.ordered,a.tube,max 19 h.choose,le_max_left _ _,
        h.choose_spec.trans (a.sorted (le_max_right _ _)),a.selberg.formula⟩

#print axioms StandardTrace.formula
#print axioms StandardTrace.spectral_unbounded
#print axioms TestData.tests
end
end Klein
