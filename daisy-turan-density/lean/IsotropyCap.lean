/-
  An independent Lean 4 / Mathlib formalisation of the algebraic core of the
  Isotropy Cap (Theorem 3.2 of `paper.pdf`).

  This is written from scratch to check the argument in `paper.pdf`.  It uses no
  code from the Star Fleet Math report on Erdős Problem #538, which the paper
  cites as [16].

  We work with the diagonal form actually used by the construction,
      B_T(l, m) = sum_{v in T} c v * l v * m v,
  so no abstract bilinear-form machinery is needed and every step is a finite-sum
  computation.

  The two facts proved are exactly the two that carry Theorem 3.2:

  * `Bil_of_add`         : the plane spanned by two isotropic relation vectors is
                           totally isotropic as soon as one further combination is
                           isotropic, in characteristic <> 2.  (Lemma 3.1.)
  * `coeffs_ne_zero`     : full support plus distinct zero positions force the
                           combination to be genuinely two-dimensional, i.e. both
                           coefficients nonzero.  (Step 3 of the proof.)
  * `isotropy_cap_core`  : the two combined -- three selected facets force the
                           parent relation plane to be totally isotropic, which is
                           what contradicts safety.

  Checked with: lake env lean IsotropyCap.lean   (Lean 4.30.0, Mathlib).
  See the section on machine verification in paper.pdf for the exact status of that check.
-/
import Mathlib

namespace IsotropyCap

variable {K : Type*} [Field K] {ι : Type*}

/-- The diagonal symmetric bilinear form with coefficients `c`, on the support `T`. -/
def Bil (c l m : ι → K) (T : Finset ι) : K := ∑ v ∈ T, c v * l v * m v

lemma Bil_symm (c l m : ι → K) (T : Finset ι) : Bil c l m T = Bil c m l T := by
  unfold Bil; exact Finset.sum_congr rfl fun v _ => by ring

/-- Expansion of the form on a linear combination.  This is the whole of
Lemma 3.1: the cross term appears with a factor `2 * a * b`. -/
lemma Bil_comb (c l₁ l₂ : ι → K) (T : Finset ι) (a b : K) :
    Bil c (fun v => a * l₁ v + b * l₂ v) (fun v => a * l₁ v + b * l₂ v) T
      = a * a * Bil c l₁ l₁ T + 2 * a * b * Bil c l₁ l₂ T + b * b * Bil c l₂ l₂ T := by
  unfold Bil
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- **Three isotropic lines kill a plane.**  If two relation vectors are isotropic
and some combination with both coefficients nonzero is also isotropic, then the
cross term vanishes -- so the form is identically zero on the plane they span. -/
theorem Bil_of_add (c l₁ l₂ : ι → K) (T : Finset ι) (a b : K)
    (hchar : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : Bil c l₁ l₁ T = 0) (h₂ : Bil c l₂ l₂ T = 0)
    (h₃ : Bil c (fun v => a * l₁ v + b * l₂ v) (fun v => a * l₁ v + b * l₂ v) T = 0) :
    Bil c l₁ l₂ T = 0 := by
  have hexp := Bil_comb c l₁ l₂ T a b
  rw [h₁, h₂, h₃] at hexp
  have h : 2 * a * b * Bil c l₁ l₂ T = 0 := by linear_combination -hexp
  have hne : (2 : K) * a * b ≠ 0 := mul_ne_zero (mul_ne_zero hchar ha) hb
  exact (mul_eq_zero.mp h).resolve_left hne

/-- The form vanishes on every vector of the plane, given the cross term vanishes. -/
theorem totally_isotropic (c l₁ l₂ : ι → K) (T : Finset ι)
    (h₁ : Bil c l₁ l₁ T = 0) (h₂ : Bil c l₂ l₂ T = 0) (h₁₂ : Bil c l₁ l₂ T = 0)
    (s t : K) :
    Bil c (fun v => s * l₁ v + t * l₂ v) (fun v => s * l₁ v + t * l₂ v) T = 0 := by
  rw [Bil_comb c l₁ l₂ T s t, h₁, h₂, h₁₂]; ring

/-- **Distinct zero positions force both coefficients nonzero.**  This is where
full support (F2) is spent: `lᵢ` vanishes exactly at `xᵢ`, and the three `xᵢ` are
distinct, so the three relation lines are pairwise distinct. -/
theorem coeffs_ne_zero (l₁ l₂ l₃ : ι → K) (x₁ x₂ : ι) (a b : K)
    (h₃ : ∀ v, l₃ v = a * l₁ v + b * l₂ v)
    (z₁ : l₁ x₁ = 0) (z₂ : l₂ x₂ = 0)
    (n₃x₁ : l₃ x₁ ≠ 0) (n₃x₂ : l₃ x₂ ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    apply n₃x₂
    rw [h₃ x₂, z₂, ha]; ring
  · intro hb
    apply n₃x₁
    rw [h₃ x₁, z₁, hb]; ring

/-- **The Isotropy Cap, algebraic core.**

Hypotheses, in the notation of `paper.pdf` §3: `T` is a parent `(r+1)`-set;
`l₁, l₂, l₃` are the relation vectors of three selected facets, extended by zero,
so `lᵢ` vanishes exactly at the omitted vertex `xᵢ` and nowhere else on `T`
(hypotheses `z₁, z₂, n₃x₁, n₃x₂` record what is needed); each is isotropic
(that is (F3)); and `l₃` lies in the plane spanned by `l₁, l₂` (that is
`dim R_T = 2`, which follows from surjectivity (F1) of any one selected facet).

Conclusion: the parent relation plane is **totally isotropic** -- which is
exactly what the safety condition (Definition 2.2) forbids. -/
theorem isotropy_cap_core (c l₁ l₂ l₃ : ι → K) (T : Finset ι) (x₁ x₂ : ι) (a b : K)
    (hchar : (2 : K) ≠ 0)
    (h₃ : ∀ v, l₃ v = a * l₁ v + b * l₂ v)
    (z₁ : l₁ x₁ = 0) (z₂ : l₂ x₂ = 0) (n₃x₁ : l₃ x₁ ≠ 0) (n₃x₂ : l₃ x₂ ≠ 0)
    (i₁ : Bil c l₁ l₁ T = 0) (i₂ : Bil c l₂ l₂ T = 0) (i₃ : Bil c l₃ l₃ T = 0) :
    ∀ s t : K, Bil c (fun v => s * l₁ v + t * l₂ v) (fun v => s * l₁ v + t * l₂ v) T = 0 := by
  obtain ⟨ha, hb⟩ := coeffs_ne_zero l₁ l₂ l₃ x₁ x₂ a b h₃ z₁ z₂ n₃x₁ n₃x₂
  have i₃' : Bil c (fun v => a * l₁ v + b * l₂ v) (fun v => a * l₁ v + b * l₂ v) T = 0 := by
    have : (fun v => a * l₁ v + b * l₂ v) = l₃ := by funext v; rw [h₃ v]
    rw [this]; exact i₃
  exact totally_isotropic c l₁ l₂ T i₁ i₂
    (Bil_of_add c l₁ l₂ T a b hchar ha hb i₁ i₂ i₃')

/-!
### The hypothesis `(2 : K) ≠ 0` is not decorative

Over a field of characteristic two the cross term `2 * a * b * Bil c l₁ l₂ T` vanishes
identically, so no information can be extracted and `Bil_of_add` is false.  Here is an
explicit witness over `ZMod 2` with four coordinates and `c ≡ 1`: the vectors
`(1,1,0,0)` and `(1,0,1,0)` are both isotropic, so is their sum `(0,1,1,0)`, yet their
cross term is `1`.
-/

/-- Explicit failure of `Bil_of_add` in characteristic two. -/
theorem char_two_counterexample :
    Bil (K := ZMod 2) (fun _ => 1) ![1, 1, 0, 0] ![1, 1, 0, 0] Finset.univ = 0 ∧
    Bil (K := ZMod 2) (fun _ => 1) ![1, 0, 1, 0] ![1, 0, 1, 0] Finset.univ = 0 ∧
    Bil (K := ZMod 2) (fun _ => 1)
      (fun v => 1 * ![1, 1, 0, 0] v + 1 * ![1, 0, 1, 0] v)
      (fun v => 1 * ![1, 1, 0, 0] v + 1 * ![1, 0, 1, 0] v) Finset.univ = 0 ∧
    Bil (K := ZMod 2) (fun _ => 1) ![1, 1, 0, 0] ![1, 0, 1, 0] Finset.univ ≠ 0 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Consequently the characteristic hypothesis in `Bil_of_add` cannot be dropped. -/
theorem Bil_of_add_needs_char_ne_two :
    ¬ ∀ (ι : Type) (_ : Fintype ι) (c l₁ l₂ : ι → ZMod 2) (T : Finset ι) (a b : ZMod 2),
        a ≠ 0 → b ≠ 0 → Bil c l₁ l₁ T = 0 → Bil c l₂ l₂ T = 0 →
        Bil c (fun v => a * l₁ v + b * l₂ v) (fun v => a * l₁ v + b * l₂ v) T = 0 →
        Bil c l₁ l₂ T = 0 := by
  obtain ⟨h₁, h₂, h₃, hne⟩ := char_two_counterexample
  intro H
  exact hne (H (Fin 4) inferInstance (fun _ => 1) ![1, 1, 0, 0] ![1, 0, 1, 0]
    Finset.univ 1 1 one_ne_zero one_ne_zero h₁ h₂ h₃)

end IsotropyCap
