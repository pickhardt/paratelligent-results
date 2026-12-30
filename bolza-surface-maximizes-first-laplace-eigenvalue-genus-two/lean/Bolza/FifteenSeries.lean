import FifteenMeasure

/-! # From the discrete spectral expansion to measures

The eigenvalue list need not be injective. The sum of Dirac masses adds
multiplicities automatically and permits zero weights. No measurability
or extra integrability hypothesis on the test functions is needed. -/

namespace Bolza.Crossing
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- The atom with index `k` has weight `w k` and lies at `σ k`. -/
def atoms (σ w : ℕ → ℝ) : Measure ℝ :=
  Measure.sum fun k => ENNReal.ofReal (w k) • Measure.dirac (σ k)

theorem atoms_support {d : ℝ} {σ : ℕ → ℝ} (w : ℕ → ℝ) (hs : ∀ k, d ≤ σ k) :
    ∀ᵐ x ∂atoms σ w, d ≤ x := by
  apply Measure.ae_sum_iff.mpr
  intro k
  exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ici).mpr (hs k)) _

/-- In the real-valued case a `HasSum` over arbitrary finite subsets
gives absolute summability. This proves the Bochner integral exists
before identifying it with the sum. -/
theorem atoms_moment {σ w : ℕ → ℝ} {f : ℝ → ℝ} {s : ℝ} (hw : ∀ k, 0 ≤ w k)
    (h : HasSum (fun k => f (σ k) * w k) s) :
    Integrable f (atoms σ w) ∧ (∫ x, f x ∂atoms σ w) = s := by
  have hi : Integrable f (atoms σ w) := by
    refine ⟨AEStronglyMeasurable.sum_measure fun _ =>
      aestronglyMeasurable_dirac.smul_measure _, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, atoms, lintegral_sum_measure]
    have term (k : ℕ) :
        (∫⁻ x, ‖f x‖ₑ ∂(ENNReal.ofReal (w k) • Measure.dirac (σ k))) =
        ENNReal.ofReal |f (σ k) * w k| := by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Real.enorm_eq_ofReal_abs,
        abs_mul, abs_of_nonneg (hw k), mul_comm |f (σ k)|, ENNReal.ofReal_mul (hw k)]
    simp_rw [term]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) h.summable.abs]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  unfold atoms at hi ⊢
  rw [integral_sum_measure hi]
  exact (h.congr_fun fun k => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw k),
      smul_eq_mul, mul_comm]).tsum_eq

/-- The genus-two specialization of Kravchuk, Mazáč and Pal,
equations (180)–(181). Index zero of `σ` denotes the first positive
eigenvalue. The constant mode is written separately as `F i 0`.
The holomorphic index is shifted by two, so its parity is unchanged. -/
structure Series (F : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (d : ℝ) (σ Q T : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ H i
  lower : ∀ k, d ≤ σ k
  q_nonneg : ∀ k, 0 ≤ Q k
  t_nonneg : ∀ k, 0 ≤ T k
  mixed : ∀ i, i < 40 →
    HasSum (fun k => F i (σ k) * (Q k - T k / 2)) (H i - F i 0)
  trace : ∀ i, i < 40 →
    HasSum (fun k => F i (σ k) * T k) ((eps i : ℝ) * H i)

namespace Series
variable {F : ℕ → ℝ → ℝ} {H σ Q T : ℕ → ℝ} {d : ℝ}

/-- Add half the second equation to the first before integrating.
In particular the signed difference need never define a positive measure. -/
theorem separate (s : Series F H d σ Q T) (i : ℕ) (hi : i < 40) :
    HasSum (fun k => F i (σ k) * Q k) ((1 + (eps i : ℝ)/2) * H i - F i 0) := by
  rw [show (1 + (eps i : ℝ)/2) * H i - F i 0 =
    H i - F i 0 + (eps i : ℝ) * H i / 2 by ring]
  exact ((s.mixed i hi).add ((s.trace i hi).div_const 2)).congr_fun fun _ => by ring

theorem equations (s : Series F H d σ Q T) :
    Equations F H d (atoms σ Q) (atoms σ T) where
  nonneg := s.nonneg
  supportQ := atoms_support Q s.lower
  supportT := atoms_support T s.lower
  intQ i hi := (atoms_moment s.q_nonneg (s.separate i hi)).1
  intT i hi := (atoms_moment s.t_nonneg (s.trace i hi)).1
  eqQ i hi := by
    rw [(atoms_moment s.q_nonneg (s.separate i hi)).2]
    ring
  eqT i hi := (atoms_moment s.t_nonneg (s.trace i hi)).2

#print axioms equations
end Series
end
end Bolza.Crossing
