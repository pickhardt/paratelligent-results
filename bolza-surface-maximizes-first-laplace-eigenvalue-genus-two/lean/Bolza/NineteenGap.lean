import NineteenGapBessel
import NineteenGapArea

/-! # The first positive eigenvalue equals the variational gap

The only spectral assumptions are an ordered full basis with its
normalized constant mode, differentiable representatives, and Green's
identity on the test domain. No eigenvalue estimate is used. -/
namespace Bolza.Quasi.Integration
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] {ν μ : Measure X}
    {p : X → ℂ → X} {b : Spectrum (Lp ℝ 2 μ)} {lam : ℕ → ℝ}
    (d : Integration ν μ p b lam)
    (area : μ = ENNReal.ofReal (4*Real.pi) • ν)
include d

theorem nonneg (i : ℕ) : 0 ≤ lam i := by
  rw [← d.mode_energy i]
  exact integral_nonneg fun _ => sq_nonneg _

include area

theorem poincare (ordered : Monotone lam) (f : X → ℝ) (g : X → ℂ)
    (reg : Tube.COne (Tube.scaled p) f g) (i : Integrable f ν)
    (j : Integrable (fun x => f x^2) ν) (k : Integrable (fun x => ‖g x‖^2) ν) :
    lam 0 * ((∫ x, f x^2 ∂ν) - (∫ x, f x ∂ν)^2) ≤ ∫ x, ‖g x‖^2 ∂ν := by
  have fi : Integrable f μ := area.symm ▸ i.smul_measure ENNReal.ofReal_ne_top
  have fj : Integrable (fun x => f x^2) μ := area.symm ▸ j.smul_measure ENNReal.ofReal_ne_top
  have fk : Integrable (fun x => ‖g x‖^2) μ := area.symm ▸ k.smul_measure ENNReal.ofReal_ne_top
  have mem := (memLp_two_iff_integrable_sq fi.aestronglyMeasurable).mpr fj
  let v := mem.toLp f
  have hv : (v : X → ℝ) =ᵐ[μ] f := mem.coeFn_toLp
  have test (n : ℕ) : Integrable (fun x => ⟪d.dφ n x,g x⟫_ℝ) μ ∧
      (∫ x, ⟪d.dφ n x,g x⟫_ℝ ∂μ) = lam n * ⟪b.fn (n+1),v⟫_ℝ := by
    rw [pairing (d.version n) hv]
    exact d.green n f g reg i j k
  have h := Energy.series_bound b v lam ordered _
    (Energy.finite_bound g d.dφ (fun n => ⟪b.fn (n+1),v⟫_ℝ) lam fk test d.gram)
  rw [d.variance area hv,scale area,mul_left_comm] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem member : lam 0 ∈ Tube.testValues ν (Tube.scaled p) := by
  have v := d.variance area (d.version 0)
  rw [b.orthogonal.norm_eq_one, b.orthogonal.inner_eq_zero (by decide : (0:ℕ) ≠ 0+1)] at v
  norm_num at v
  have pos : 0 < (∫ x, (d.φ 0 x)^2 ∂ν) - (∫ x, d.φ 0 x ∂ν)^2 := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 4*Real.pi)
    rw [← v]
    exact one_pos
  refine ⟨d.φ 0,d.dφ 0,d.smooth 0,d.int 0,d.square 0,d.energy 0,pos,?_⟩
  apply (eq_div_iff pos.ne').mpr
  apply mul_left_cancel₀ (by positivity : (4:ℝ)*Real.pi ≠ 0)
  rw [mul_left_comm,← v,mul_one,← scale area,d.mode_energy]

theorem first_of_ordered (ordered : Monotone lam) : lam 0 = Tube.firstGap ν p := by
  have h : ∀ r ∈ Tube.testValues ν (Tube.scaled p), lam 0 ≤ r := by
    rintro _ ⟨f,g,reg,i,j,k,pos,rfl⟩
    exact (le_div_iff₀ pos).mpr (d.poincare area ordered f g reg i j k)
  exact le_antisymm (le_csInf ⟨_,d.member area⟩ h) (csInf_le ⟨lam 0,h⟩ (d.member area))

theorem first (ordered : Monotone lam) (_positive : 0 < lam 0) :
    lam 0 = Tube.firstGap ν p := d.first_of_ordered area ordered

#print axioms poincare
#print axioms member
#print axioms first_of_ordered
end
end Bolza.Quasi.Integration
