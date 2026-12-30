import MBRayleigh

/-! # Total area and the integrated curvature equation

The coframe determinant is a density with respect to the reference
measure. Equality of the two total areas forces the Laplacian term in
the uniformization equation to have zero integral. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory ComplexTest
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

variable {S : Type} [MeasurableSpace S] {u : S → ℝ} {m : S → ℂ}

theorem lap_closed {μ : Measure S} [IsFiniteMeasure μ] {L : S → ℝ}
    (area : μ.real Set.univ = 8 * Real.pi)
    (mass : (∫ x, Coframe.area (Real.exp (u x)) (m x) ∂μ) = 8 * Real.pi)
    (eq : ∀ x, L x * (1-‖m x‖^2) + 1 = Coframe.area (Real.exp (u x)) (m x)) :
    Integrable (fun x => L x * (1-‖m x‖^2)) μ ∧
    (∫ x, L x * (1-‖m x‖^2) ∂μ) = 0 := by
  have i : Integrable (fun x => Coframe.area (Real.exp (u x)) (m x)) μ := by
    by_contra k
    rw [integral_undef k] at mass
    exact (mul_pos (by norm_num : (0:ℝ) < 8) Real.pi_pos).ne mass
  have h (x : S) : L x * (1-‖m x‖^2) = Coframe.area (Real.exp (u x)) (m x) - 1 :=
    eq_sub_of_add_eq (eq x)
  simp only [h]
  refine ⟨i.sub (integrable_const (1:ℝ)),?_⟩
  rw [integral_sub i (integrable_const (1:ℝ)),mass,integral_const,smul_eq_mul,mul_one,area,sub_self]

def rescaledArea (μ : Measure S) (u : S → ℝ) (m : S → ℂ) :=
  μ.withDensity (fun x => ENNReal.ofReal (Coframe.area (Real.exp (u x)) (m x)))

theorem integral_scaled (μ : Measure S) (hu : Measurable u) (hm : Measurable m)
    (sm : ∀ x, ‖m x‖ < 1) (f : S → ℝ) :
    (∫ x, f x ∂rescaledArea μ u m) = ∫ x, Coframe.area (Real.exp (u x)) (m x) * f x ∂μ := by
  have k : Measurable (fun x => Coframe.area (Real.exp (u x)) (m x)) := by
    simp only [Coframe.area_eq]
    exact (hu.exp.pow_const 2).mul (measurable_const.sub (hm.norm.pow_const 2))
  rw [rescaledArea,integral_withDensity_eq_integral_toReal_smul k.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have p : 0 ≤ 1 - ‖m x‖^2 := by nlinarith only [sm x,norm_nonneg (m x)]
  simp only [Coframe.area_eq,ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) p),smul_eq_mul]

theorem scaled_finite (μ : Measure S) [IsFiniteMeasure μ] [TopologicalSpace S]
    [CompactSpace S] [BorelSpace S] (hu : Continuous u) (hm : Continuous m) :
    IsFiniteMeasure (rescaledArea μ u m) := by
  have c : Continuous (fun x => |Coframe.area (Real.exp (u x)) (m x)|) := by
    simp only [Coframe.area_eq]
    exact (((Real.continuous_exp.comp hu).pow 2).mul (continuous_const.sub (hm.norm.pow 2))).abs
  have h : Integrable (fun x => |Coframe.area (Real.exp (u x)) (m x)|) μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply isFiniteMeasure_withDensity
  have k := (lintegral_ofReal_ne_top_iff_integrable h.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => abs_nonneg _))).mpr h
  exact (lt_of_le_of_lt (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (le_abs_self _)))
    (lt_of_le_of_ne le_top k)).ne

#print axioms lap_closed
#print axioms integral_scaled
#print axioms scaled_finite
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
