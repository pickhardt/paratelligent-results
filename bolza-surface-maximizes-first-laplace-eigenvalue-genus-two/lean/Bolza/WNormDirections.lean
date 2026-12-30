import WNormBasis
import EighteenFirstMatrix

/-! # The two triples of real coordinates for a deformation

We use the plus triple obtained by multiplication by minus i. The
coefficient sizes and the sign in the expansion then match the
deformation formula in the Beltrami chart. -/
namespace Bolza.Quasi.Weight
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {v : Fin 3 → Lp ℂ 2 μ}

theorem sum_ae (f : Fin 3 → X → ℂ) (rep : ∀ i, (v i : X → ℂ) =ᵐ[μ] f i)
    (c : Fin 3 → ℂ) :
    ((∑ i, c i • v i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => ∑ i, c i * f i x := by
  let u := fun i => c i • v i
  have one (i : Fin 3) : (u i : X → ℂ) =ᵐ[μ] fun x => c i * f i x := by
    filter_upwards [Lp.coeFn_smul (c i) (v i),rep i] with x h e
    change (c i • v i : Lp ℂ 2 μ) x = _
    rw [h,Pi.smul_apply,e,smul_eq_mul]
  change ((∑ i, u i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] _
  rw [Fin.sum_univ_three]
  filter_upwards [Lp.coeFn_add (u 0 + u 1) (u 2),Lp.coeFn_add (u 0) (u 1),
    one 0,one 1,one 2] with x e e' a b d
  rw [e,Pi.add_apply,e',Pi.add_apply,a,b,d,Fin.sum_univ_three]

theorem directions (hv : Orthonormal ℂ v)
    (H : Submodule ℝ (Lp ℂ 2 μ)) (rank : Module.finrank ℝ H = 6)
    (h : ∀ i, v i ∈ H) (hi : ∀ i, (-Complex.I) • v i ∈ H)
    (f : Fin 3 → X → ℂ) (rep : ∀ i, (v i : X → ℂ) =ᵐ[μ] f i)
    (u : Lp ℂ 2 μ) (hu : u ∈ H) :
    ∃ a b : First.V, ‖u‖^2 = First.sq a + First.sq b ∧
      (u : X → ℂ) =ᵐ[μ] fun x => ∑ i, ((b i : ℂ) - (a i : ℂ) * Complex.I) * f i x := by
  obtain ⟨a,b,e,k⟩ := expand hv H rank h hi u hu
  refine ⟨a,b,?_,?_⟩
  · rw [k,Fin.sum_univ_three,First.sq,First.sq]
    ring
  · rw [e]
    simp_rw [mul_comm Complex.I]
    exact sum_ae f rep (fun i => (b i : ℂ) - (a i : ℂ) * Complex.I)

#print axioms sum_ae
#print axioms directions
end
end Bolza.Quasi.Weight
