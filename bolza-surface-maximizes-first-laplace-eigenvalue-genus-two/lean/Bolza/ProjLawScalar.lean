import ProjLawJet

/-! # Covariance of normalized projected gradients

Each row of the first representation is a signed coordinate. Hence
normalizing each column independently commutes with every row. This
applies both before and after an equivariant spectral projection.
-/
namespace Bolza.Quasi.Surface.MirrorGerm
open MeasureTheory Mirrors Lens
open Moment
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}
    {a : Frame μ}

private theorem row (i j : Fin 3) :
    (∃ k, (∀ v, T i v j = v k) ∧ (∀ v, State.vect i v j = v k)) ∨
    (∃ k, (∀ v, T i v j = -v k) ∧ (∀ v, State.vect i v j = -v k)) := by
  fin_cases i <;> fin_cases j
  · exact .inl ⟨0,fun _ => rfl,fun _ => rfl⟩
  · exact .inr ⟨1,fun _ => rfl,fun _ => rfl⟩
  · exact .inl ⟨2,fun _ => rfl,fun _ => rfl⟩
  · exact .inl ⟨1,fun _ => rfl,fun _ => rfl⟩
  · exact .inr ⟨0,fun _ => rfl,fun _ => rfl⟩
  · exact .inl ⟨2,fun _ => rfl,fun _ => rfl⟩
  · exact .inr ⟨2,fun _ => rfl,fun _ => rfl⟩
  · exact .inl ⟨1,fun _ => rfl,fun _ => rfl⟩
  · exact .inr ⟨0,fun _ => rfl,fun _ => rfl⟩

def normalizeProject (P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) (f : Lp ℝ 2 μ) :=
  let v := P (‖f‖⁻¹ • f)
  ‖v‖⁻¹ • v

theorem normalized_law {f : Fin 3 → Lp ℝ 2 μ} (law : Law a f T)
    (P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) (comm : ∀ i u, P (a.pull i u) = a.pull i (P u)) :
    Law a (fun j => normalizeProject P (f j)) T := by
  intro i
  have eq (u : Lp ℝ 2 μ) :
      a.pull i (normalizeProject P u) = normalizeProject P (a.pull i u) := by
    simp only [normalizeProject,map_smul,norm_smul,(a.pull i).norm_map,comm]
  refine ae_all_iff.mpr fun j => ?_
  filter_upwards [a.pull_ae i (normalizeProject P (f j)),
    ae_all_iff.mpr (fun k => Lp.coeFn_neg (normalizeProject P (f k)))] with x e h
  rw [← e,eq]
  rcases row i j with ⟨k,t,_⟩ | ⟨k,t,_⟩
  · rw [law.same i j k t,t]
  · have neg (u : Lp ℝ 2 μ) : normalizeProject P (-u) = -normalizeProject P u := by
      simp only [normalizeProject,norm_neg,smul_neg,map_neg]
    rw [law.neg i j k t,neg,t,h k]
    rfl

variable [TopologicalSpace X] (b : MirrorGerm p a)

omit [MeasurableSpace X] [TopologicalSpace X] in
private theorem grad_neg {u : X → ℝ} (v : C2 p u) (x : X) :
    grad p (fun y => -u y) x = -grad p u x := by
  have h := (AtJet.constant 0).minus (AtJet.ofSmooth (v x))
  simpa only [zero_sub,grad,chart] using congrArg Jet.g h.2

include b in
private theorem pulled (c : Calculus μ p) (F : Fin 3 → Lp ℝ 2 μ) (law : Law a F T)
    (φ : Fin 3 → X → ℝ) (rep : ∀ j, (F j : X → ℝ) =ᵐ[μ] φ j)
    (sm : ∀ j, C2 p (φ j)) (i j : Fin 3) :
    ∀ᵐ x ∂μ, star (grad p (φ j ∘ a.g i) x) =
      State.vect i (fun k => star (grad p (φ k) x)) j := by
  have u := (orthogonal_pull _ (b.iso i) _ (sm j)).1
  have e : (a.pull i (F j) : X → ℝ) =ᵐ[μ] φ j ∘ a.g i := by
    filter_upwards [a.pull_ae i (F j),(a.mp i).quasiMeasurePreserving.ae (rep j)] with x hx ex
    exact hx.trans ex
  rcases row i j with ⟨k,t,v⟩ | ⟨k,t,v⟩
  · rw [law.same i j k t] at e
    filter_upwards [c.gradient_ae u (sm k) (e.symm.trans (rep k))] with x hx
    rw [hx,v]
  · rw [law.neg i j k t] at e
    have d : φ j ∘ a.g i =ᵐ[μ] fun x => -(φ k x) := by
      filter_upwards [e,Lp.coeFn_neg (F k),rep k] with x hx nx kx
      rw [← hx,nx,Pi.neg_apply,kx]
    have r : C2 p (fun x => -φ k x) := fun x => (sm k x).neg
    filter_upwards [c.gradient_ae u r d] with x hx
    rw [hx,grad_neg (sm k),star_neg,v]

theorem gradient_law (c : Calculus μ p) (F : Fin 3 → Lp ℝ 2 μ) (law : Law a F T)
    (φ : Fin 3 → X → ℝ) (rep : ∀ j, (F j : X → ℝ) =ᵐ[μ] φ j)
    (sm : ∀ j, C2 p (φ j)) (g : Fin 3 → Lp ℂ 2 μ)
    (dg : ∀ j, (g j : X → ℂ) =ᵐ[μ] fun x => star (grad p (φ j) x)) :
    ∀ i, ∀ᵐ x ∂μ, ∀ j, g j (a.g i x) = b.phase i x *
      (if i = 1 then State.vect i (fun k => g k x) j else star (State.vect i (fun k => g k x) j)) := by
  intro i
  have all := ae_all_iff.mpr dg
  filter_upwards [all,(a.mp i).quasiMeasurePreserving.ae all,
    ae_all_iff.mpr (b.pulled c F law φ rep sm i)] with x h u v
  intro j
  rw [u j,b.pull_star i x _ (sm j),show (fun k => g k x) =
    (fun k => star (grad p (φ k) x)) from funext h,← v j,star_star]

#print axioms normalized_law
#print axioms gradient_law
end
end Bolza.Quasi.Surface.MirrorGerm
