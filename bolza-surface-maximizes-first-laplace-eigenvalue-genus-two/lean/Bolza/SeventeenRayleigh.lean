import SeventeenConstruct

/-! # The variational first gap

The definition takes an infimum of quotients of C¹ functions in
centered orthonormal charts. The admissibility conditions include
integrability. Thus the convention that a nonintegrable Bochner
integral is zero cannot supply an artificial test with zero energy.
Only the explicitly constructed test needs to be admissible. -/
namespace Bolza.Tube
open Set MeasureTheory Real
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

variable {X : Type} [MeasurableSpace X]

def testValues (ν : Measure X) (chart : X → ℂ → X) : Set ℝ :=
  {r | ∃ F G, COne chart F G ∧ Integrable F ν ∧ Integrable (fun x => (F x)^2) ν ∧
    Integrable (fun x => ‖G x‖^2) ν ∧
    0 < (∫ x, (F x)^2 ∂ν) - (∫ x, F x ∂ν)^2 ∧
    r = (∫ x, ‖G x‖^2 ∂ν) / ((∫ x, (F x)^2 ∂ν) - (∫ x, F x ∂ν)^2)}

def firstGap (ν : Measure X) (p : X → ℂ → X) := sInf (testValues ν (scaled p))

theorem variational {ν : Measure X} {chart : X → ℂ → X} {d : ℝ}
    (hd : 0 ≤ d) (gap : d ≤ sInf (testValues ν chart)) {F : X → ℝ} {G : X → ℂ}
    (hc : COne chart F G) (i : Integrable F ν)
    (j : Integrable (fun x => (F x)^2) ν) (k : Integrable (fun x => ‖G x‖^2) ν) :
    d * ((∫ x, (F x)^2 ∂ν) - (∫ x, F x ∂ν)^2) ≤ ∫ x, ‖G x‖^2 ∂ν := by
  have bdd : BddBelow (testValues ν chart) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,g,_,_,_,_,h,rfl⟩
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.le
  rcases le_or_gt ((∫ x, (F x)^2 ∂ν) - (∫ x, F x ∂ν)^2) 0 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd h) (integral_nonneg fun _ => sq_nonneg _)
  · exact (le_div_iff₀ h).mp (gap.trans (csInf_le bdd ⟨F,G,hc,i,j,k,h,rfl⟩))

namespace Immersion
variable [TopologicalSpace X] [T2Space X] [BorelSpace X] {ν : Measure X} {ℓ d ξ : ℝ}
    {chart : X → ℂ → X} (c : Immersion ν ℓ chart) (e : Eigenmode ξ)

theorem int_energy : Integrable (fun x => ‖c.G e x‖^2) ν := by
  rw [← c.work e]
  have h := (c.coord.joint (c.cOne e)).2
  have dc := (contDiff_one_iff_deriv.mp e.profile_C1).2
  exact (c.unfold_integral (c.source e) (((dc.comp continuous_snd).div_const R).mul h)).1

include c in
theorem area_min (gap : d ≤ sInf (testValues ν chart)) (high : 3.838878 ≤ d) :
    2*π ≤ ℓ * sinh R := by
  obtain ⟨_,⟨m⟩⟩ := mode_exists
  have hd := m.pos.le.trans (m.bound.le.trans high)
  obtain ⟨i,h⟩ := c.mass m
  have ha := m.a_pos
  have hp : 0 < 2*π := by positivity
  have pos : 0 < ∫ y, c.F m y ∂ν := by
    rw [h]
    exact div_pos (mul_pos (mul_pos c.pos ha) (sinh_pos_iff.mpr (by norm_num [R]))) hp
  have b := compare_mass m.pos (m.bound.le.trans high) pos
    (integral_nonneg fun _ => sq_nonneg _)
    (variational hd gap (c.cOne m) i (c.int_sq m) (c.int_energy m)) (c.energy_le m)
  rw [h,le_div_iff₀ hp] at b
  apply le_of_mul_le_mul_left _ ha
  linarith only [b]

#print axioms int_energy
#print axioms area_min
end Immersion
end
end Bolza.Tube
