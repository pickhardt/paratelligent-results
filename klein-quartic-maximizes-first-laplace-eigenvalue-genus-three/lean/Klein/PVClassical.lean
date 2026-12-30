import PVDirichlet
/-! # Equality of the classical and metric Rayleigh infima

D selects the smooth test space (C² suffices); gradient gives the norm
of the classical gradient. The data contain neither a claimed spectral
value nor a density or Rayleigh comparison assumption. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]

structure Calculus (X : Type) [MetricSpace X] where
  D : (X → ℝ) → Prop
  gradient : (X → ℝ) → X → ℝ
  regular : ∀ u, D u → Along u (gradient u)
  area : letI := borel X
         letI : BorelSpace X := ⟨rfl⟩
         0 < (μH[2] : Measure X).real univ
  solve : letI := borel X
          letI : BorelSpace X := ⟨rfl⟩
          ∀ (f : X → ℝ) (L : ℝ≥0), LipschitzWith L f → (∫ x, f x ∂μH[2]) = 0 →
          ∃ u, D u ∧ (∫ x, u x ∂μH[2]) = 0 ∧ Nonempty (Motion μH[2] f u (gradient u))

namespace Calculus
variable (a : Calculus X)
def values : Set ℝ :=
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  {r | ∃ u, a.D u ∧ (∫ x, u x ∂μH[2]) = 0 ∧ 0 < (∫ x, u x ^ 2 ∂μH[2]) ∧
    (∫ x, a.gradient u x ^ 2 ∂μH[2]) / (∫ x, u x ^ 2 ∂μH[2]) = r}

def eigenvalue : ℝ := sInf a.values

theorem positive_value {v : ℝ} (h : v ∈ a.values) : 0 ≤ v := by
  obtain ⟨_,_,_,p,rfl⟩ := h
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) p.le

theorem nonneg : 0 ≤ a.eigenvalue := Real.sInf_nonneg (fun _ h => a.positive_value h)

variable [CompactSpace X]

theorem transfer {g : ℝ} (p : 0 ≤ g) (lb : ∀ v ∈ a.values, g ≤ v) : g ≤ first X := by
  borelize X
  have t : 0 < (μH[2] : Measure X).real univ := a.area
  haveI : IsFiniteMeasure (μH[2] : Measure X) := by
    refine ⟨lt_top_iff_ne_top.mpr fun bad => t.ne' ?_⟩
    rw [measureReal_def,bad,ENNReal.toReal_top]
  haveI : NeZero (μH[2] : Measure X) := by
    refine ⟨fun bad => t.ne' ?_⟩
    rw [bad];simp
  obtain ⟨z,k⟩ := centered_test X
  rw [first_def]
  refine le_csInf ⟨_,_,k,rfl⟩ ?_
  rintro _ ⟨f,h,rfl⟩
  obtain ⟨L,c⟩ := h.lip
  obtain ⟨u,d,zero,⟨m⟩⟩ := a.solve f L c h.mean
  apply poincare_step p h (a.regular u d) m
  rcases lt_or_ge 0 (∫ x, u x ^ 2 ∂μH[2]) with pos|neg
  · exact (le_div_iff₀ pos).mp (lb _ ⟨u,d,zero,pos,rfl⟩)
  · exact (mul_nonpos_of_nonneg_of_nonpos p neg).trans (integral_nonneg fun _ => sq_nonneg _)

theorem inhabited : a.values.Nonempty := by
  by_contra h
  have p : 0 ≤ first X + 1 := by linarith only [first_nonneg X]
  have t := a.transfer p fun x hx => False.elim (h ⟨x,hx⟩)
  linarith only [t]

theorem equality : a.eigenvalue = first X := by
  apply le_antisymm
  · exact a.transfer a.nonneg (fun _ h => csInf_le ⟨0,fun _ r => a.positive_value r⟩ h)
  apply le_csInf a.inhabited
  rintro _ ⟨u,d,z,m,rfl⟩
  borelize X
  have t : 0 < (μH[2] : Measure X).real univ := a.area
  haveI : IsFiniteMeasure (μH[2] : Measure X) := by
    refine ⟨lt_top_iff_ne_top.mpr fun bad => t.ne' ?_⟩
    rw [measureReal_def,bad,ENNReal.toReal_top]
  exact rayleigh_of_along (a.regular u d) z m

#print axioms equality
end Calculus
end
end Klein.Hexagonal.Poisson
