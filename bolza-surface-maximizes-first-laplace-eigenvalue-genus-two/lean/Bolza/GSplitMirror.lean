import GSplitGraph
import GTensorIso
import ProjLawJet
import WAction

/-! # Mirror symmetries of the closed gradient graph

In a reflected frame the gradient undergoes the inverse orthogonal
frame change. This is the real linear twist by the conjugate of the
mirror phase, including complex conjugation for reversing mirrors.
-/
namespace Bolza.Green
open MeasureTheory Quasi.Surface Quasi.Mirrors Quasi.Weight
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}
    {a : Frame μ} (b : MirrorGerm p a)

private theorem mirror_inverse (i : Fin 3) (x : X) (v : ℂ) :
    (if i = 1 then b.phase i x * v else star (b.phase i x * v)) = (b.A i x).symm v := by
  apply (b.A i x).injective
  rw [(b.A i x).apply_symm_apply,b.orient,MirrorGerm.phase]
  have h : ‖b.A i x 1‖ = 1 := by rw [(b.A i x).norm_map,norm_one]
  have nz := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  rw [show star (b.A i x 1) = _ from (Complex.inv_eq_conj h).symm]
  split <;> simp only [star_star,mul_inv_cancel_left₀ nz]

theorem gradientGraph_mirrors (hm : ∀ i, AEStronglyMeasurable (b.phase i) μ) :
    ∀ i, ∃ V : Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 μ, ∀ v : Lp ℝ 2 μ × Lp ℂ 2 μ,
      (a.pull i v.1,V v.2) ∈ (gradientGraph μ p).space ↔ v ∈ (gradientGraph μ p).space := by
  intro i
  let r := fun x => star (b.phase i x)
  have meas : AEStronglyMeasurable r μ :=
    continuous_star.comp_aestronglyMeasurable (hm i)
  have unit : ∀ x, ‖r x‖ = 1 := fun x => (norm_star _).trans (b.unit i x)
  refine ⟨twist (a.g i) (a.mp i) r meas unit i,gradientGraph_inv μ p (a.g i) (a.mp i)
    (a.pull i) _ (fun x => (b.A i x).symm) (a.pull_ae i) ?_
    (fun f hf => (orthogonal_pull _ (b.iso i) f hf).1) ?_
    (inverse_pull _ (b.iso i)) (fun x => (b.A i x).symm.injective)⟩
  · intro u
    filter_upwards [twist_ae (a.g i) (a.mp i) r meas unit i u] with x hx
    rw [hx]
    simp only [r,star_star]
    exact mirror_inverse b i x _
  · intro f hf x
    rw [b.chain i x f hf]
    exact (b.A i x).symm_apply_apply _

#print axioms gradientGraph_mirrors
end
end Bolza.Green
