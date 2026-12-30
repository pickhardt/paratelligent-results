import NineteenCalculus

/-! # Local smoothness across the two cutoff circles

The numerical jet estimates are needed almost everywhere. Smoothness
on the exceptional set follows instead from the full local sum,
including all terms that start or stop contributing at the point. -/
namespace Bolza.Quasi.Surface
open Filter Topology
noncomputable section

def Mixture (F : ℂ → ℝ) : Prop :=
  ∃ (n : ℕ) (V W : Fin n → ℂ → ℝ),
    (∀ i, ContDiffAt ℝ 2 (V i) 0) ∧ (∀ i, ContDiffAt ℝ 2 (W i) 0) ∧
    (∑ i, W i 0) ≠ 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ), F z = (∑ i, W i z * V i z) / ∑ i, W i z

theorem Mixture.smooth {F : ℂ → ℝ} (h : Mixture F) : ContDiffAt ℝ 2 F 0 := by
  obtain ⟨n,V,W,v,w,pos,eq⟩ := h
  have a : ContDiffAt ℝ 2 (fun z => ∑ i, W i z * V i z) 0 :=
    ContDiffAt.sum (fun i _ => (w i).mul (v i))
  have b : ContDiffAt ℝ 2 (fun z => ∑ i, W i z) 0 := ContDiffAt.sum (fun i _ => w i)
  exact (a.div b pos).congr_of_eventuallyEq eq
#print axioms Mixture.smooth
end
end Bolza.Quasi.Surface
