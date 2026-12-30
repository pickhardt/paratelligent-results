import MCCut

/-! # The eikonal energy formula for truncated profiles
Use the scalar chain rule for bounded functions in the domain of
the Dirichlet form. The eikonal identity is needed only in the
open collar, since the derivative at the truncation radius vanishes. -/
namespace Klein.Primitive.Lifted
open MeasureTheory Real Filter Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 27000
variable {l : ℕ → ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {lam b : ℝ} {n : ℕ} {W : Weak lam X}

structure LocalForm (W : Weak lam X) (μ : Measure X) where
  density : (X → ℝ) → X → ℝ
  energy : ∀ h, W.domain h → W.energy h = ∫ x, density h x ∂μ
  zero : ∀ h, W.domain h → ∀ᵐ x ∂μ, h x = 0 → density h x = 0
  chain : ∀ h, W.domain h → (∃ C, ∀ x, |h x| ≤ C) →
    ∀ f d : ℝ → ℝ, (∀ s, HasDerivAt f (d s) s) → Continuous d →
      W.domain (f ∘ h) ∧ ∀ᵐ x ∂μ, density (f ∘ h) x = d (h x)^2 * density h x

namespace LocalForm
variable (F : LocalForm W μ) {r : X → ℝ} {side : X → Bool} {c : Bool}

theorem gradient (hr : ∀ x, 0 ≤ r x) (hm : Measurable r)
    (split : MeasurableSet {x | side x = c}) (pos : ∀ᵐ x ∂μ, 0 < r x)
    (dom : W.domain (mask r side c))
    (unit : ∀ᵐ x ∂μ, side x = c → 0 < r x → r x < 0.9 → F.density (mask r side c) x = 1)
    (f d : ℝ → ℝ) (h : ∀ s, HasDerivAt f (d s) s) (k : Continuous d) (endpt : d 0.9 = 0) :
    W.domain (f ∘ mask r side c) ∧
    W.energy (f ∘ mask r side c) = ∫ x in {x | side x = c ∧ r x ≤ 0.9}, d (r x)^2 ∂μ := by
  have bounded (x : X) : |mask r side c x| ≤ 0.9 := by
    unfold mask
    split
    · rw [abs_of_nonneg (le_min (hr x) (by norm_num))]
      exact min_le_right _ _
    · norm_num
  obtain ⟨u,v⟩ := F.chain _ dom ⟨_,bounded⟩ f d h k
  refine ⟨u,?_⟩
  have near : MeasurableSet {x | side x = c ∧ r x ≤ 0.9} :=
    split.inter (measurableSet_le hm measurable_const)
  rw [F.energy _ u,← integral_indicator near]
  apply integral_congr_ae
  filter_upwards [v,unit,pos,F.zero _ dom] with x hx hu hp hz
  rw [hx]
  by_cases s : side x = c
  · rcases lt_trichotomy (r x) 0.9 with t|t|t
    · rw [hu s hp t]
      simp [Set.indicator,mask,s,t.le,min_eq_left t.le]
    · simp [Set.indicator,mask,s,t,endpt]
    · simp [Set.indicator,mask,s,not_le.mpr t,min_eq_right t.le,endpt]
  · rw [hz (by simp [mask,s])]
    simp [Set.indicator,s]

#print axioms gradient
end LocalForm
end
end Klein.Primitive.Lifted
