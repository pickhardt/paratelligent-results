import ProjLawJet

/-! # The two-dimensional mirror representation on gradients

The oblique mirror mixes both columns of the auxiliary pair. A common
real normalization commutes with this mixture. The chain rule and
Green's identity transport the scalar law to complex components.
-/
namespace Bolza.Quasi.Surface.MirrorGerm
open MeasureTheory Mirrors Lens Moment
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 15000

private theorem mix_row (i : Fin 3) (j : Fin 2) :
    ∃ u v : ℝ, (∀ w, E i w j = u*w 0 + v*w 1) ∧
      (∀ w, State.extra i w j = u • w 0 + v • w 1) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1,0,by simp [E],by simp [State.extra]⟩
  · exact ⟨0,1,by simp [E],by simp [State.extra]⟩
  · exact ⟨1,0,by simp [E],by simp [State.extra]⟩
  · exact ⟨0,-1,by simp [E],by simp [State.extra]⟩
  · exact ⟨-(1/2),e,fun _ => rfl,by simp [State.extra,neg_div]⟩
  · exact ⟨e,1/2,fun _ => rfl,fun _ => rfl⟩

variable {X : Type} {p : X → ℂ → X}

private theorem grad_scale {f : X → ℝ} (h : C2 p f) (u : ℝ) (x : X) :
    grad p (fun y => u * f y) x = u • grad p f x := by
  change (chartJet (fun z => u * chart p f x z)).g = _
  rw [chartJet_mul contDiffAt_const (h x),(AtJet.constant u).2]
  simp only [Jet.mul,smul_zero,add_zero]
  rfl

private theorem grad_mix {f g : X → ℝ} (h : C2 p f) (k : C2 p g) (u v : ℝ) (x : X) :
    grad p (fun y => u*f y + v*g y) x = u • grad p f x + v • grad p g x := by
  rw [← grad_scale h u x,← grad_scale k v x]
  exact congrArg Jet.g (chartJet_add (contDiffAt_const.mul (h x)) (contDiffAt_const.mul (k x)))

variable [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
    {a : Frame μ} (b : MirrorGerm p a)

include b in
private theorem mix_pulled (c : Calculus μ p) (F : Fin 2 → Lp ℝ 2 μ) (law : Law a F E)
    (φ : Fin 2 → X → ℝ) (rep : ∀ j, (F j : X → ℝ) =ᵐ[μ] φ j)
    (sm : ∀ j, C2 p (φ j)) (r : ℝ) (i : Fin 3) (j : Fin 2) :
    ∀ᵐ x ∂μ, star (grad p ((fun y => r * φ j y) ∘ a.g i) x) =
      State.extra i (fun k => r • star (grad p (φ k) x)) j := by
  obtain ⟨u,v,t,w⟩ := mix_row i j
  have pull := (orthogonal_pull _ (b.iso i) _ (sm j)).1
  have s : C2 p ((fun y => r * φ j y) ∘ a.g i) := fun x => contDiffAt_const.mul (pull x)
  have k : C2 p (fun y => u*φ 0 y + v*φ 1 y) :=
    fun x => (contDiffAt_const.mul (sm 0 x)).add (contDiffAt_const.mul (sm 1 x))
  have d : C2 p (fun y => r * (u*φ 0 y + v*φ 1 y)) := fun x => contDiffAt_const.mul (k x)
  have e' : ((fun y => r * φ j y) ∘ a.g i) =ᵐ[μ] fun y => r * (u*φ 0 y + v*φ 1 y) := by
    filter_upwards [(a.mp i).quasiMeasurePreserving.ae (rep j),law i,rep 0,rep 1] with x e l z o
    simp only [Function.comp_apply,← e,l j,t,z,o]
  filter_upwards [c.gradient_ae s d e'] with x hx
  rw [hx,grad_scale k,grad_mix (sm 0) (sm 1),w]
  simp only [star_smul,star_trivial,star_add,smul_add]
  rw [smul_comm r u,smul_comm r v]

theorem auxiliary_law (c : Calculus μ p) (F : Fin 2 → Lp ℝ 2 μ) (law : Law a F E)
    (φ : Fin 2 → X → ℝ) (rep : ∀ j, (F j : X → ℝ) =ᵐ[μ] φ j)
    (sm : ∀ j, C2 p (φ j)) (r : ℝ) (g : Fin 2 → Lp ℂ 2 μ)
    (dg : ∀ j, (g j : X → ℂ) =ᵐ[μ] fun x => r • star (grad p (φ j) x)) :
    ∀ i, ∀ᵐ x ∂μ, ∀ j, g j (a.g i x) = b.phase i x *
      (if i = 1 then State.extra i (fun k => g k x) j else star (State.extra i (fun k => g k x) j)) := by
  intro i
  have all := ae_all_iff.mpr dg
  filter_upwards [all,(a.mp i).quasiMeasurePreserving.ae all,
    ae_all_iff.mpr (b.mix_pulled c F law φ rep sm r i)] with x h u v
  intro j
  have m : C2 p (fun y => r * φ j y) := fun z => contDiffAt_const.mul (sm j z)
  have t := b.pull_star i x _ m
  rw [grad_scale (sm j),star_smul,star_trivial] at t
  rw [u j,t,show (fun k => g k x) =
    (fun k => r • star (grad p (φ k) x)) from funext h,← v j,star_star]

#print axioms auxiliary_law
end
end Bolza.Quasi.Surface.MirrorGerm
