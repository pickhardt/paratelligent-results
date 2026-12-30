import FSCenter
import CInputs

/-! A two-point condition on distance implies both the global Lipschitz
test property and the exact infinitesimal energy law. No choices of
normal coordinates in the target or differentiable transition germs. -/
namespace Klein.Hexagonal.Stretch
open Stability Tiles.Triangulation Standard Standard.MirrorCut
open MeasureTheory Broken Filter Set ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective Changed
open _root_.Metric
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000
open scoped ComplexConjugate Topology
variable {u : UpperUniformization} {g : ℝ} {X : Type} [MetricSpace X]
  {s : ScalarInputs u g} {m : Faces → ℂ} {w : KleinCurve → ℝ}
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def adapt (s : ScalarInputs u g) (w : KleinCurve → ℝ)
    (sm : ∀ x, ‖m x‖ < 1) (e : KleinCurve ≃ₜ X) (x : Faces) : ℂ → X :=
  e ∘ point s x ∘ (normalize (Real.exp_pos (w (u.placeMap x))) (sm x)).symm

variable (s w) (sm : ∀ x, ‖m x‖ < 1) (e : KleinCurve ≃ₜ X)

theorem adapt_zero (x : Faces) : adapt s w sm e x 0 = e (u.placeMap x) := by
  simp only [adapt,Function.comp_apply,map_zero,point_zero]

theorem adapt_around (x : Faces) : Around (adapt s w sm e x) := by
  intro V hV
  let L := (normalize (Real.exp_pos (w (u.placeMap x))) (sm x)).symm
  rw [adapt_zero,← point_zero s x,adapt,image_comp,image_comp]
  apply e.isOpenMap.image_mem_nhds
  apply point_around
  have t : L '' V ∈ 𝓝 (L 0) := L.toHomeomorph.isOpenMap.image_mem_nhds hV
  rw [map_zero] at t
  exact t

variable {s w sm e}

theorem pulled {f : KleinCurve → ℝ} (hf : smooth u f) (x : Faces) :
    let v := diskRead u f ∘ centerChart s x
    let A := (normalize (Real.exp_pos (w (u.placeMap x))) (sm x)).symm.toContinuousLinearMap
    ContDiffAt ℝ 1 ((f ∘ e.symm) ∘ adapt s w sm e x) 0 ∧
      HasFDerivAt ((f ∘ e.symm) ∘ adapt s w sm e x) ((fderiv ℝ v 0).comp A) 0 := by
  intro v A
  have eq : (f ∘ e.symm) ∘ adapt s w sm e x = v ∘ A := by
    funext z
    simp only [adapt,Function.comp_apply,Homeomorph.symm_apply_apply]
    rfl
  have i := mem_ball_zero_iff.mpr (chart_in s x (z:=0) (by simp))
  have d : ContDiffAt ℝ 1 v 0 :=
    ((hf.contDiffAt (isOpen_ball.mem_nhds i)).comp 0 (centerChart_smooth s x)).of_le (by norm_num)
  rw [eq]
  have dd : ContDiffAt ℝ 1 v (A 0) := by rwa [map_zero]
  refine ⟨dd.comp 0 A.contDiff.contDiffAt,?_⟩
  have j : HasFDerivAt v (fderiv ℝ v 0) (A 0) := by
    rw [map_zero]
    exact (d.differentiableAt (by norm_num)).hasFDerivAt
  exact j.comp 0 A.hasFDerivAt

theorem change {x : Faces} (tan : Tangent (adapt s w sm e x))
    {f : KleinCurve → ℝ} (hf : smooth u f) :
    slope (f ∘ e.symm) (e (u.placeMap x)) = ‖Changed.grad s m w f x‖ := by
  rw [← adapt_zero s w sm e x, exact_slope tan (adapt_around s w sm e x)
    (pulled (s:=s) (w:=w) (sm:=sm) (e:=e) hf x).2]
  exact norm_chain _ _ _ _ (normalize_dual _ _)

theorem onto (u : UpperUniformization) : Function.Surjective u.placeMap := by
  obtain ⟨H,D⟩ := u.glue
  intro t
  obtain ⟨y,rfl⟩ := H.surjective t
  obtain ⟨z,rfl⟩ := Quotient.exists_rep y
  exact ⟨z,(D z).symm⟩

theorem lip (tan : ∀ x, Tangent (adapt s w sm e x))
    {f : KleinCurve → ℝ} (hf : smooth u f) :
    ∃ K : ℝ≥0, LipschitzWith K (f ∘ e.symm) := by
  letI : CompactSpace KleinCurve := Projectivization.compact
  letI : CompactSpace X := e.compactSpace
  apply global_lipschitz
  intro y
  obtain ⟨x,rfl⟩ := (e.surjective.comp (onto u)) y
  rw [Function.comp_apply,← adapt_zero s w sm e x]
  exact local_lip (tan x) (adapt_around s w sm e x)
    (pulled (s:=s) (w:=w) (sm:=sm) (e:=e) hf x).1

#print axioms change
#print axioms lip
end
end Klein.Hexagonal.Stretch
